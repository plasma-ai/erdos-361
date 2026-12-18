module

public import Erdos361.Exact.ThirteenJoinData
import Erdos361.UpperBound.Rows.T5b.Lev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The short prefix after four windows at eleven thirty-sixths

A competitive mass forces the product of the step and the Lev
parameter to be at most three. The interval for fifteen terms
contains the target when the product is three, and the interval
for sixteen terms does so in the other cases.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LevBranches

theorem thirteen_join_growth_score {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : ThirteenJoinData U S P a)
    (ha : 59 / 1050 ≤ a) (hb : a ≤ 631 / 10000) :
    7 * a / 8 + P (11 / 36 - 4 * a) < 1 / 18 := by
  by_contra! hscore
  have ht : 0 ≤ 11 / 36 - 4 * a := by linarith
  have hp : 0 < P (11 / 36 - 4 * a) := by linarith
  obtain ⟨b, d, k, hd, hk, htop, hlo, -, hfill⟩ := T5b.donorLev D.hP D.hD ht hp
  have hkd : k * d ≤ 3 := by
    by_contra! h
    have h₄ : (4 : ℝ) ≤ (k : ℝ) * d := by exact_mod_cast (show 4 ≤ k * d by omega)
    linarith only [ha, hscore, htop, hlo, mul_le_mul_of_nonneg_right h₄ hp.le]
  have hd' := (Nat.le_mul_of_pos_left d hk).trans hkd
  have hk' := (Nat.le_mul_of_pos_right k hd).trans hkd
  have harity : 2 * k ≤ (if k * d = 3 then 15 else 16) ∧ d ∣ 4620 ∧
      d ∣ (if k * d = 3 then 15 else 16) := by
    interval_cases d <;> interval_cases k <;> norm_num at hkd <;> norm_num
  have h := hfill _ harity.1 harity.2.1 (Or.inr harity.2.2)
  interval_cases d <;> interval_cases k <;> norm_num at hkd <;> norm_num [levL, levU] at h hlo
  all_goals rcases h with h | h <;> linarith only [ha, hb, hscore, htop, hlo, h]

end Erdos361.Reciprocal
