module

public import Erdos361.Exact.FifthRiseConductor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Small least scales on the rise to two fifths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Pair windows down from the anchor until the retained prefix fits
the conductor bound with a strict saving. -/
theorem fifth_rise_tiny {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a r s : ℝ} (D : FifthRiseData U S P a r s)
    (ha : a ≤ 3 / 100) : False := by
  have ha₀ := D.ha
  let k := ⌈(4 / 15 + a / 2) / a⌉₊
  have hl : 4 / 15 + a / 2 ≤ k * a := (div_le_iff₀ ha₀).mp (Nat.le_ceil _)
  have hu : ((k : ℝ) - 1) * a < 4 / 15 + a / 2 := by
    rw [← lt_div_iff₀ ha₀, sub_lt_iff_lt_add]
    exact Nat.ceil_lt_add_one (by positivity)
  let t := 23 / 60 - k * a
  have ht₀ : 43 / 600 ≤ t := by dsimp [t]; linarith
  have ht₁ : t ≤ 7 / 60 := by dsimp [t]; linarith
  have hp : P t ≤ t ^ 2 := by
    refine (fifth_rise_conductor D (by linarith : 1 / 20 ≤ t) le_rfl (by linarith)).trans ?_
    rw [← sq]
    apply div_le_self (sq_nonneg t)
    nlinarith only [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ 1 - t / 4 by linarith)]
  have hpair := reverseWindows D.hP.toIsProfile ha₀.le (fifth_rise_pair D) (23 / 60) k
    (by linarith) (by linarith)
  rw [sum_windowMass_range] at hpair
  have hm : 1 / 12 ≤ P (23 / 60) := by
    linarith only [D.hm, Shared.profile_sub_le D.hP.toIsProfile D.hl.le]
  have hsave : t ^ 2 + (23 / 60 - t) / 4 < 1 / 12 := by
    nlinarith only [ht₀, mul_nonneg (sub_nonneg.mpr ht₀) (sub_nonneg.mpr ht₁)]
  dsimp only [t] at hp hsave
  linarith only [hm, hpair, hp, hsave]

end Erdos361.Reciprocal
