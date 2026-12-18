module

public import Erdos361.Exact.HalfMiddleReverse
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The limiting profile above eleven twenty-fourths

Reflecting the final interval in the target minus the least member
leaves enough mass for the translated Lev intervals at arities four
through six. At step one the width also bounds the least positive scale.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem half_middle_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 11 / 24 < c) (hch : c ≤ 1 / 2) (hm : c - 1 / 3 ≤ P c) (ha : 0 ≤ a) :
    P (1 / 3) = 0 := by
  apply Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hmin := half_middle_reverse hP hS hc hch hm ha
  by_contra! halt
  have ht : 0 < 1 - a - c := by linarith
  have href := T3.profile_sub_le_of_reflect (j := 1) (β := c) hP ht
    (by linarith) (by norm_num)
  have hmass : 1 / 6 - a / 2 ≤ P (1 - a - c) := by linarith
  have hpos : 0 < P (1 - a - c) := by linarith
  obtain ⟨d, j, ρ, b, hd, hj, hab, hbt, hpack, hlev⟩ := T3.prefixLev hP ht.le hpos
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h3 : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 3 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h3 hpos.le]
  have hd₂ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₂ := (Nat.le_mul_of_pos_left j hd).trans hdj
  rcases show d = 1 ∨ d = 2 by omega with rfl | rfl
  · have h₄ := hlev 4 (by omega) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    rcases show j = 1 ∨ j = 2 by omega with rfl | rfl
    · have h₅ := hlev 5 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
      have h₆ := hlev 6 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
      norm_num at hpack h₄ h₅ h₆
      rcases h₄ with h₄ | h₄
      · linarith
      rcases h₅ with h₅ | h₅
      · linarith
      rcases h₆ with h₆ | h₆ <;> linarith
    · norm_num at hpack h₄
      rcases h₄ with h₄ | h₄ <;> linarith
  · obtain rfl : j = 1 := by omega
    have h₄ := hlev 4 (by decide) (hS.mono fun n hn => by
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr (by omega),
        (ZMod.natCast_eq_zero_iff 4 2).mpr (by decide), zero_mul])
    norm_num at hpack h₄
    rcases h₄ with h₄ | h₄ <;> linarith

end Erdos361.Reciprocal
