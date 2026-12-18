module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minimum scales near one half

For a candidate scale `2 - 4c < a < 1/3`, reflection in the target minus
the least positive member leaves a prefix whose width is less than three
times its mass. Its Lev intervals at arities four through six force a hit.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- For even targets, a sufficiently large positive minimum scale forces
the whole limiting mass above one third. -/
theorem half_large_even {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a) (heven : ∀ᶠ n : ℕ in U, Even n)
    (hc : 17 / 36 ≤ c) (hch : c ≤ 1 / 2) (hm : c - 1 / 3 ≤ P c)
    (ha : 2 - 4 * c < a) : 1 / 3 ≤ a := by
  by_contra! halt
  have ht : 0 < 1 - a - c := by linarith
  have htrim := T3.profile_sub_le_of_reflect (j := 1) (β := c) hP ht
    (by linarith) (by norm_num)
  have hmass : 1 / 6 - a / 2 ≤ P (1 - a - c) := by linarith
  have hpos : 0 < P (1 - a - c) := by linarith
  obtain ⟨d, j, ρ, b, hd, hj, hab, hbt, hpack, hlev⟩ := T3.prefixLev hP ht.le hpos
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h₃ : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 3 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h₃ hpos.le]
  have hd₂ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₂ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have htypes : d = 1 ∧ j = 1 ∨ d = 1 ∧ j = 2 ∨ d = 2 ∧ j = 1 := by
    interval_cases d <;> interval_cases j <;> omega
  rcases htypes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- For step and parameter one, at least one of the three intervals straddles the target.
    have h₄ := hlev 4 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h₅ := hlev 5 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h₆ := hlev 6 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hpack h₄ h₅ h₆
    rcases h₄ with h₄ | h₄
    · linarith
    rcases h₅ with h₅ | h₅
    · linarith
    rcases h₆ with h₆ | h₆ <;> linarith
  · -- For parameter two, the fourfold interval suffices.
    have h₄ := hlev 4 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hpack h₄
    rcases h₄ with h₄ | h₄ <;> linarith
  · -- At step two, every even target belongs to the fourfold lattice.
    have h₄ := hlev 4 (by decide) (heven.mono fun n hn => by
      rw [hn.natCast_zmod_two, (ZMod.natCast_eq_zero_iff 4 2).mpr (by decide), zero_mul])
    norm_num at hpack h₄
    rcases h₄ with h₄ | h₄ <;> linarith

/-- The large minimum case for targets divisible by six. -/
theorem half_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 17 / 36 < c) (hch : c ≤ 1 / 2) (hm : c - 1 / 3 ≤ P c)
    (ha : 2 - 4 * c < a) : 1 / 3 ≤ a :=
  half_large_even hP (hS.mono fun _ hn => even_iff_two_dvd.mpr
    ((by decide : 2 ∣ 6).trans hn.1)) hc.le hch hm ha

end Erdos361.Reciprocal
