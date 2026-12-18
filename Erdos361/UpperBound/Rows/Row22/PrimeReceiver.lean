module

public import Erdos361.UpperBound.Rows.Row22.RampCap
import Erdos361.Certificates.Row22PrimeReceiver
import Erdos361.Certificates.T7Ceilings.Sound
import Erdos361.UpperBound.Rows.Row22.Ceilings
import Erdos361.UpperBound.Rows.Row22.Ranks
import Erdos361.UpperBound.Rows.T7.DenseZero
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.PairCapAssembly
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The common order-eleven and order-thirteen receiver on the row 22 ramp -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row22

open Shared Certificates.Row22Prime Certificates.T7Ceilings

/-- The prime receiver uses the worst row bounds at 27/70, and already gives the benchmark
1/12 at the left endpoint. -/
theorem rampPrimeCap : RampPrimeCap := by
  intro U S P a s e b C θ hP hs₁ hs₂ ha hex he hb₀ h0C hcard hbC hθ hb htail
  classical
  have he₀ : 0 < e := by rcases he with rfl | rfl <;> norm_num
  let _ : NeZero e := ⟨he₀.ne'⟩
  have hs₀ : 0 < s := by linarith
  have has : a ≤ s := by
    by_contra! h
    have := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale s h.le
    linarith
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) hs₀.le e
  have hμ₀ := labelMass_nonneg hL
  obtain ⟨hempty, hpack, hii, hiii, hiv⟩ := pairCapRows U S P a s (15 / 32) e b C θ μ
    hP he₀ hs₀ (by linarith) (by norm_num) has h0C hθ hb htail hL.mass
  let Q := positiveLabels μ
  have hQb (c : ZMod e) (hc : c ∈ C) : b - c ∉ Q := fun h => by
    have := (mem_positiveLabels.mp h).2
    rw [hempty c hc] at this
    exact lt_irrefl 0 this
  have hbCC (c₁ c₂ : ZMod e) (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) : c₁ + c₂ ≠ b := fun h =>
    hbC (Finset.mem_add.mpr ⟨c₁, h₁, c₂, h₂, h⟩)
  have he9 : e ≠ 9 := by rcases he with rfl | rfl <;> decide
  have he3 : e ∈ ({9, 11, 13} : Finset ℕ) := by
    rcases he with rfl | rfl <;> decide
  obtain ⟨u, u', huu, hub⟩ := exists_normalizingUnit e he3 b hb₀ (fun h => (he9 h).elim)
  rw [ite_eq_right he9] at hub
  have hcancel (x : ZMod e) : u' * (u * x) = x := by
    rw [← mul_assoc, mul_comm u' u, huu, one_mul]
  have hinj : Function.Injective (fun x : ZMod e => u * x) := fun x x' h => by
    rw [← hcancel x, ← hcancel x']
    exact congrArg (u' * ·) h
  let C' := C.image (fun x => u * x)
  let Q' := Q.image (fun x => u * x)
  let b' : ZMod e := ((e - 1 : ℕ) : ZMod e)
  have hu'b : u' * b' = b := by change u' * (((e - 1 : ℕ) : ZMod e)) = b; rw [← hub, hcancel]
  have hpre (x : ZMod e) (hx : x ∈ Q') : u' * x ∈ Q := by
    obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp hx
    rw [← hpw, hcancel]
    exact hp
  have hsumw {k : ℕ} (w : Fin k → ZMod e) (hwb : ∑ i, w i = b') : ∑ i, u' * w i = b := by
    rw [← Finset.mul_sum, hwb, hu'b]
  have hC'disj : Disjoint C' (C'.image fun c => b' - c) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, hxy⟩ := Finset.mem_image.mp hx'
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hz
    apply hbCC c₁ c₂ hc₁ hc₂
    have h := congrArg (u' * ·) hxy
    simp only [mul_sub, hu'b, hcancel] at h
    rw [← h]
    ring
  have hQ'disj : Disjoint Q' (C'.image fun c => b' - c) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, hxy⟩ := Finset.mem_image.mp hx'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    apply hQb c hc
    have h := congrArg (u' * ·) hxy
    simp only [mul_sub, hu'b, hcancel] at h
    rwa [h]
  have hQ'₀ : (0 : ZMod e) ∉ Q' := fun h => by
    have hz := hpre 0 h
    rw [mul_zero] at hz
    exact (mem_positiveLabels.mp hz).1 rfl
  have hrows : PrimeRows e b' C' Q' (fun x => μ (u' * x)) := by
    refine ⟨fun r _ => (hpack (u' * r)).trans (by linarith), ?_, ?_, ?_, ?_, ?_⟩
    · intro h11
      subst e
      rw [mul_zero]
      have h := T7.labelMass_zero_le hP (by decide) hs₀.le has hL (not_labelTail_eleven hP hs₁ hs₂ hex)
      exact h.trans (max_le (by linarith) (by linarith))
    · intro h13
      subst e
      rw [mul_zero]
      have h := T7.labelMass_zero_le hP (by decide) hs₀.le has hL (not_labelTail_thirteen hP hs₁ hs₂ hex)
      exact h.trans (max_le (by linarith) (by linarith))
    · intro k w hk _ hw hwC
      obtain ⟨c, hc, hcW⟩ := Finset.mem_image.mp hwC
      have h := congrArg (u' * ·) hcW
      simp only [mul_sub, hu'b, hcancel, Finset.mul_sum] at h
      have hCw : b - ∑ i, u' * w i ∈ C := by rwa [← h]
      have h := hii k (fun i => u' * w i) hk (fun i => mem_positiveLabels.mp (hpre _ (hw i))) hCw
      have hkS := mul_le_mul_of_nonneg_left hs₂ (show (0 : ℝ) ≤ k by positivity)
      linarith
    · intro k w hk _ hw hwb
      have h := hiii k (fun i => u' * w i) hk (fun i => mem_positiveLabels.mp (hpre _ (hw i))) (hsumw w hwb)
      rw [max_eq_right (by linarith : 0 ≤ 15 / 32 - s)] at h
      rw [mul_zero]
      have hkS := mul_le_mul_of_nonneg_left hs₂ (show (0 : ℝ) ≤ k by positivity)
      linarith [max_le_max_left 0 (sub_le_sub_right hkS 1)]
    · intro k w hk _ hw hwb hwC
      obtain ⟨i, hi⟩ := hwC
      obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp hi
      have hiC : u' * w i ∈ C := by rw [← hcw, hcancel]; exact hc
      have h := hiv k (fun i => u' * w i) hk (fun i => mem_positiveLabels.mp (hpre _ (hw i)))
        (hsumw w hwb) ⟨i, hiC⟩
      rw [max_eq_right (by linarith : 0 ≤ 15 / 32 - s)] at h
      have hweak := max_le_max_left 0 (show 1 - ((k : ℝ) - 1) * s - a ≤ 1 - ((k : ℝ) - 1) * s by
        linarith)
      have hk₀ : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k))
      have hkS := mul_le_mul_of_nonneg_left hs₂ hk₀
      have hcompare := max_le_max_left 0 (sub_le_sub_right hkS 1)
      rcases le_total 0 (1 - ((k : ℝ) - 1) * s) with hp | hp
      · rw [max_eq_right hp] at hweak
        linarith [le_max_left 0 (((k : ℝ) - 1) * (27 / 70) - 1)]
      · rw [max_eq_left hp] at hweak
        rw [max_eq_right (by linarith : 0 ≤ ((k : ℝ) - 1) * s - 1)] at hcompare
        linarith
  have hC'₀ : (0 : ZMod e) ∈ C' := Finset.mem_image.mpr ⟨0, h0C, mul_zero u⟩
  have hcard' : 2 * C'.card + 1 = e := by
    dsimp only [C']
    rw [Finset.card_image_of_injective _ hinj]
    exact hcard
  have hcert := primeReceivers_bound e he C' Q' (fun x => μ (u' * x)) hC'₀ hcard' hC'disj hQ'disj
    hQ'₀ (fun _ => hμ₀ _) hrows
  dsimp only [Q'] at hcert
  rw [Finset.sum_image fun x _ y _ h => hinj h, mul_zero] at hcert
  simp only [hcancel] at hcert
  have htotal := sum_eq_positiveLabels hμ₀
  change (∑ r, μ r) = μ 0 + ∑ r ∈ Q, μ r at htotal
  rw [← htotal, sum_labelMass hP.toIsProfile hL, mul_div_cancel_left₀ _ (by positivity : (e : ℝ) ≠ 0)] at hcert
  linarith

/-- The large-order rank bounds complete the ramp cap once the small orders are settled. -/
theorem capRamp_of_rank (hrank : RampRankCap) : T7.CapRamp :=
  capRamp_of_receivers rampPrimeCap hrank

/-- The actual-period pair cap holds in all nine classes of the row 22 ramp. -/
theorem capRamp : T7.CapRamp :=
  capRamp_of_rank rampRankCap

end Erdos361.Row22
