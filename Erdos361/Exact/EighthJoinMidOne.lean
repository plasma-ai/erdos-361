module

public import Erdos361.Exact.EighthJoinData
public import Erdos361.UpperBound.General.ShortDonor
import Erdos361.Exact.ElevenExtendWord
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row4.Donor
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOneRows
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A dense step-one prefix at the switch

If the eighth interval starts at or above the target, the triple
interval extends immediately to the right of the cutoff. A projected
word from inside that interval bounds the mass at the paired height.
The double of the prefix and the reflected fivefold sum then conflict.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b : ℝ}

/-- Move the top slot a little into the filled interval, lowering the
two equal slots to keep the budget. -/
private theorem eighth_join_mid_projection (D : EighthJoinData U S P a)
    (hs : s = 23 / 60) (ha : 0 < a) {L R : ℝ} (hl : L ≤ s) (hu : s < R)
    (hfill : ∀ u v : ℝ, L < u → v < R →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, u * n ≤ z → (z : ℝ) ≤ v * n → z ∈ S n) :
    windowMass P a s + 2 * windowMass P a ((1 + a - s) / 2) ≤ a := by
  let t := (1 + a - s) / 2
  by_contra! h
  let δ := windowMass P a s + 2 * windowMass P a t - a
  have hδ : 0 < δ := sub_pos.mpr h
  obtain ⟨r, hsr, hr⟩ := exists_between (lt_min hu (lt_min (show s < s + δ by linarith)
    (show s < 1 by linarith)))
  obtain ⟨hrR, hr⟩ := lt_min_iff.mp hr
  obtain ⟨hrδ, hr₁⟩ := lt_min_iff.mp hr
  obtain ⟨v, hrv, hvR⟩ := exists_between hrR
  obtain ⟨l, hsl, hlr⟩ := exists_between hsr
  obtain ⟨u, hsu, hul⟩ := exists_between hsl
  have hlim (x : ℝ) : Tendsto (fun n : ℕ => x * n / n) U (𝓝 x) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [D.hP.le_atTop (eventually_gt_atTop 0)] with n hn
    exact (mul_div_cancel_right₀ x (Nat.cast_pos.mpr hn).ne').symm
  have he := profile_eq_add_of_filled D.hP.toIsProfile (by linarith : 0 ≤ l)
    hlr.le (hlim u) (hlim v) hul hrv (hfill u v (hl.trans_lt hsu) hvR)
  let z := t - (r - s) / 2
  have hx := leastPositive_actualPeriod D.hP ha
  have hw := windowMassBounds U S P _ _ D.hP.toIsProfile hx
  have hz : 0 ≤ z := by
    unfold z t
    linarith
  have hp := eleven_projection_word D.hP
    (D.hS.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn.1) hx
    (by linarith : 0 ≤ l) hlr (by linarith) (by decide : 2 ≤ 3)
    ![r, z, z] 0 rfl (by intro i; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three, z, t]; linarith)
  simp [Fin.sum_univ_three] at hp
  have hz' : z ≤ t := by unfold z; linarith
  have hloc := hw.2.1 z t hz'
  unfold δ at hrδ
  unfold z at hloc hp
  linarith only [hloc, hrδ, hp, hw.1 hsr.le]

/-- The dense parameter-one prefix cannot have its eighth interval
entirely above the target. -/
theorem eighth_join_mid_one (D : EighthJoinData U S P a) (hs : s = 23 / 60)
    (hl : 1 / 9 ≤ a) (hu : a ≤ 18 / 145) (hb : b ≤ s - 2 * a)
    (hp : 1 / 12 - 5 / 8 * a ≤ P (s - 2 * a))
    (hv : windowMass P a (s - a) ≤ a / 4)
    (hw : P (s - 2 * a) ≤ b - a) (hw' : b - a ≤ 2 * P (s - 2 * a))
    (h₈ : 1 ≤ 8 * a + 2 * (b - a) - 2 * P (s - 2 * a))
    {y : ℕ → ℕ} (hblim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hspan : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hev : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊(s - 2 * a) * n⌋₊ ∧
      differenceStep (prefixMembers (S n) ⌊(s - 2 * a) * n⌋₊) (leastPositive (S n)) = 1 ∧
      leastPositive (S n) ∈ prefixMembers (S n) ⌊(s - 2 * a) * n⌋₊ ∧
      prefixMembers (S n) ⌊(s - 2 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (hfill : ∀ u v : ℝ, 3 * a + 2 * (b - a) - 2 * P (s - 2 * a) < u →
      v < 3 * a + (b - a) + 2 * P (s - 2 * a) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, u * n ≤ z → (z : ℝ) ≤ v * n → z ∈ S n) : False := by
  let t := (1 + a - s) / 2
  have hword := eighth_join_mid_projection D hs (by linarith) (by linarith) (by linarith) hfill
  have hp' : 0 < P (s - 2 * a) := by linarith
  have hd := Row4.donorDouble D.hP (by linarith) hp' (d := 1) le_rfl
    hblim hspan (hev.mono fun _ h => ⟨h.2.2.1, h.1, h.2.2.2⟩) (hev.mono fun _ h => h.2.1)
  simp only [Nat.cast_one, div_one, min_eq_right (show P (s - 2 * a) + (b - a) ≤
    3 * P (s - 2 * a) by linarith only [hw'])] at hd
  have h₅ := Row4.profile_sub_le_of_stepOne_reflection_affine D.hP hp' hblim hspan hev
    (by decide : 1 ≤ 5) (by simpa using hw) (by norm_num; linarith only [hw']) le_rfl le_rfl
  norm_num at h₅
  have h₁ := profile_monotone D.hP.toIsProfile (show 1 - 5 * b ≤ t by unfold t; linarith)
  have h₂ := profile_sub_le D.hP.toIsProfile (show s - a ≤ 2 * b by linarith)
  have h₃ := profile_sub_le_max D.hP.toIsProfile (1 - 5 * a) s
  have h₄ := profile_sub_le_max D.hP.toIsProfile (2 * a) (t - a)
  have hm : P s = 1 / 12 := by rw [hs, D.hm]
  change windowMass P a s + 2 * windowMass P a t ≤ a at hword
  unfold windowMass at hword hv
  rw [show s - a - a = s - 2 * a by linarith] at hv
  rcases max_choice 0 (s - (1 - 5 * a)) with hR | hR <;>
    rcases max_choice 0 (t - a - 2 * a) with hT | hT <;>
      unfold t at * <;> linarith

end Erdos361.Reciprocal
