module

public import Erdos361.Exact.EighthPlateauData
import all Erdos361.Exact.EighthPlateauMid
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A short prefix on the plateau above three eighths

At the required mass the Lev parameter times the step is at most
three. Parameter one fills part of the gap above the cutoff after
four additions. Otherwise ten additions reach the omitted target.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The bottom prefix is too small to allow an unbounded fivefold
projection of the preceding window. -/
theorem eighth_plateau_twelve_donor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s)
    (hl : 1 / 12 ≤ a) (hu : a ≤ 23 / 240) :
    P (s - 3 * a) < 1 / 12 - 17 * a / 20 := by
  by_contra! h
  have hs := D.hu
  have hp : 0 < P (s - 3 * a) := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, -, hb, -, hw, hw', -, -, -, hfill⟩ :=
    T3.prefixLevBlock_mem D.hP (by linarith [D.hl]) hp
  have hdj : d * j ≤ 3 := by
    by_contra! hge
    have hprod : (4 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast hge
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd' := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj' := (Nat.le_mul_of_pos_left j hd).trans hdj
  by_cases hj₁ : j = 1
  · subst j
    have h₄ := eighth_plateau_mid_gap D hd (hfill 4 (by decide))
    interval_cases d <;> norm_num at h₄ hw hw' <;>
      rcases h₄ with h₄ | h₄ <;> linarith
  have hj₂ : 2 ≤ j := by omega
  have hd₁ : d = 1 := by
    rcases (show j = 2 ∨ j = 3 by omega) with rfl | rfl <;> omega
  subst d
  have h₁₀ := hfill 10 (by omega) 1 1 (by
    interval_cases j <;> norm_num at hw hw' ⊢ <;> linarith) (by
    interval_cases j <;> norm_num at hw hw' ⊢ <;> linarith)
  obtain ⟨n, hn, hmiss⟩ := (h₁₀.and D.hP.omits).exists
  exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))

end Erdos361.Reciprocal
