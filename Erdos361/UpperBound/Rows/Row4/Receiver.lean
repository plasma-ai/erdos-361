module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.Certificates.T7CapOrders.WideThirteen
import Erdos361.Certificates.T7Ceilings.Sound
import Erdos361.UpperBound.Rows.Row4.LevPrefix
import Erdos361.UpperBound.Rows.T7.DenseZero
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.PairCapAssembly
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The order-thirteen receiver on the small scales

At `23/60`, an order-thirteen half support whose labels have tails from `37/80`
is excluded under excess on multiples of `420`. The widened receiver check needs
only nonnegativity of the least scale. The dense-zero row uses the order-thirteen
zero-label ceiling at `2/15`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row4

open Shared Certificates.T7CapOrders Certificates.T7Ceilings

/-- **The order-thirteen receiver.** Its half support at tail height `37/80`
contradicts excess at `23/60`. -/
theorem not_thirteenReceiver {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {b : ZMod 13} {C : Finset (ZMod 13)} {θ : ℕ → ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (hH : 1 / 12 < P (23 / 60))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 13) = b) (hb₀ : b ≠ 0) (h0C : 0 ∈ C)
    (hcard : 2 * C.card + 1 = 13) (hmiss : b ∉ C + C)
    (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 13) ∈ C → (37 / 80 : ℝ) * n + θ n ≤ z → z ∈ S n) :
    False := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have has : a ≤ 23 / 60 := by
    by_contra! h
    have := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (23 / 60) h.le
    linarith
  obtain ⟨μ, lam, hprofile⟩ := exists_labelProfile U (S := S) (s := 23 / 60) (by norm_num) 13
  obtain ⟨hempty, hpack, htailRow, hzero, hreceiver⟩ :=
    pairCapRows U S P a (23 / 60) (37 / 80) 13 b C θ μ hP (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) has h0C hθ hb htail hprofile.mass
  have hNoTail := not_zeroTail hP h420 hH (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hdense := T7.labelMass_zero_le hP (by decide) (by norm_num) has hprofile hNoTail
  -- Multiplication by a unit carries the target to the checked label, twelve.
  obtain ⟨u, u', huu, hub⟩ := exists_normalizingUnit 13 (by simp) b hb₀ (by norm_num)
  have hub' : u * b = 12 := by simpa using hub
  have hcancel (x : ZMod 13) : u' * (u * x) = x := by
    rw [← mul_assoc, mul_comm u' u, huu, one_mul]
  have hinj : Function.Injective (fun x : ZMod 13 => u * x) := fun x y h => by
    simpa only [hcancel] using congrArg (u' * ·) h
  have hu'b : u' * 12 = b := by rw [← hub', hcancel]
  let D := C.image (fun x => u * x)
  let m (r : ZMod 13) := μ (u' * r)
  let Q := positiveLabels m
  have hpre {r : ZMod 13} (hr : r ∈ D) : u' * r ∈ C := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    rwa [hcancel]
  have hpos {r : ZMod 13} (hr : r ∈ Q) : u' * r ≠ 0 ∧ 0 < μ (u' * r) := by
    obtain ⟨hr₀, hrpos⟩ := mem_positiveLabels.mp hr
    exact ⟨fun h => hr₀ (by rw [← one_mul r, ← huu, mul_assoc, h, mul_zero]), hrpos⟩
  have hsum {k : ℕ} (w : Fin k → ZMod 13) :
      ∑ i, u' * w i = u' * ∑ i, w i := by rw [Finset.mul_sum]
  have hword {k : ℕ} {w : Fin k → ZMod 13} (hw : ∑ i, w i = 12) :
      ∑ i, u' * w i = b := by rw [hsum, hw, hu'b]
  have hD : Disjoint D (D.image fun c => 12 - c) := by
    refine Finset.disjoint_left.mpr fun r hr hr' => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr'
    have h := hpre hr
    rw [mul_sub, hu'b] at h
    exact hmiss (Finset.mem_add.mpr ⟨_, h, _, hpre ht, sub_add_cancel _ _⟩)
  have hQ : Disjoint Q (D.image fun c => 12 - c) := by
    refine Finset.disjoint_left.mpr fun r hr hr' => ?_
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr'
    have h := (hpos hr).2
    rw [mul_sub, hu'b, hempty _ (hpre hc)] at h
    exact lt_irrefl _ h
  have hrows : WideThirteenRows D Q m := by
    refine ⟨fun r _ => (hpack (u' * r)).trans (by linarith), ?_, ?_, ?_, ?_⟩
    · change μ (u' * 0) ≤ 19 / 60
      rw [mul_zero]
      exact hdense.trans (max_le (by norm_num) (by linarith))
    · intro k w hk _ hw hc
      have hc' := hpre hc
      rw [mul_sub, hu'b, ← hsum] at hc'
      exact htailRow k (fun i => u' * w i) hk (fun i => hpos (hw i)) hc'
    · intro k w hk _ hw hb'
      have h := hzero k (fun i => u' * w i) hk (fun i => hpos (hw i)) (hword hb')
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 37 / 80 - 23 / 60)] at h
      simpa only [m, mul_zero] using h
    · intro k w hk _ hw hb' hc
      obtain ⟨i, hi⟩ := hc
      have h := hreceiver k (fun i => u' * w i) hk (fun i => hpos (hw i)) (hword hb') ⟨i, hpre hi⟩
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 37 / 80 - 23 / 60)] at h
      have hm : max 0 (1 - ((k : ℝ) - 1) * (23 / 60) - a) ≤
          max 0 (1 - ((k : ℝ) - 1) * (23 / 60)) := max_le_max le_rfl (by linarith)
      exact h.trans (by linarith)
  have hm : ∀ r, 0 ≤ m r := fun r => labelMass_nonneg hprofile (u' * r)
  have hbound := wideThirteen_bound D Q m (Finset.mem_image.mpr ⟨0, h0C, mul_zero u⟩)
    (by rw [Finset.card_image_of_injective _ hinj]; exact hcard) hD hQ
    (fun h => (mem_positiveLabels.mp h).1 rfl) hm hrows
  have hsumMass : ∑ r, m r = ∑ r, μ r := by
    refine Fintype.sum_bijective (fun x => u' * x) ⟨fun x y h => ?_, fun y => ⟨u * y, hcancel y⟩⟩
      _ _ (fun _ => rfl)
    simpa only [← mul_assoc, huu, one_mul] using congrArg (u * ·) h
  have htotal := sum_labelMass hP.toIsProfile hprofile
  rw [← sum_eq_positiveLabels hm, hsumMass, htotal] at hbound
  linarith

end Erdos361.Row4
