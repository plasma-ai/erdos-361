module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The short prefix in the three-window case

Its width can equal three times its limiting mass. In particular
the Lev types with step times parameter equal to three must also
be checked. Six, seven and eight summands suffice for all types.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem four_small_right_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 2 / 5 < s) (hs1 : s < 5 / 12) (ha : a ≤ (3 * s - 1) / 2)
    (ha' : a ≤ (1 - s) / 5) (hm : s / 3 - a ≤ P (s - 2 * a)) : False := by
  have hp : 0 < P (s - 2 * a) := by linarith
  obtain ⟨d, j, ρ, b, hd, hj, hab, hbc, hw, hhit⟩ := T3.prefixLev hP (by linarith) hp
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h4 : (4 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h4 hp.le]
  have hd3 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj3 := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j <;> try omega
  · have h7 := hhit 7 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h8 := hhit 8 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hw h7 h8
    rcases h7 with h | h <;> rcases h8 with h' | h' <;> linarith
  · have h7 := hhit 7 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hw h7
    rcases h7 with h | h <;> linarith
  · have h7 := hhit 7 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hw h7
    rcases h7 with h | h <;> linarith
  · have h8 := hhit 8 (by decide) (by
      filter_upwards [hS] with n hn
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 210).trans hn.1),
        (ZMod.natCast_eq_zero_iff 8 2).mpr (by decide), zero_mul])
    norm_num at hw h8
    rcases h8 with h | h <;> linarith
  · have h6 := hhit 6 (by decide) (by
      filter_upwards [hS] with n hn
      rw [(ZMod.natCast_eq_zero_iff n 3).mpr ((by decide : 3 ∣ 210).trans hn.1),
        (ZMod.natCast_eq_zero_iff 6 3).mpr (by decide), zero_mul])
    norm_num at hw h6
    rcases h6 with h | h <;> linarith

end Erdos361.Reciprocal
