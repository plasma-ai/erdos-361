module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Large minimum scales between seven sixteenths and the order-five transition -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The first application of the interval theorem bounds the minimum.
Reflecting the top part in the target minus the minimum leaves enough
mass for a second application on the shorter prefix. -/
theorem order_five_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a) (h6 : ∀ᶠ n in U, 6 ∣ n)
    (hl : 7 / 16 < c) (hu : c < 17 / 36) (hm : P c = (2 * c - 1 / 4) / 5) :
    a < P c := by
  by_contra! ha
  have hwidth : a ≤ c - 2 * P c := by
    obtain ⟨d, j, ρ, b, hd, hj, _, hbc, hpack, hlev⟩ :=
      T3.prefixLev hP (by linarith : 0 ≤ c) (by linarith)
    by_contra! hbad
    have hdj : d * j < 2 := by
      by_contra! h
      have h' : (2 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ P c)]
    have hd' := (Nat.le_mul_of_pos_right d hj).trans_lt hdj
    have hj' := (Nat.le_mul_of_pos_left j hd).trans_lt hdj
    obtain rfl : d = 1 := by omega
    obtain rfl : j = 1 := by omega
    have ht := hlev 3 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have hf := hlev 4 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at ht hf hpack
    rcases ht with h | h
    · linarith
    rcases hf with h' | h' <;> linarith
  have ht : 0 < 1 - a - c := by linarith
  have htrim := T3.profile_sub_le_of_reflect (j := 1) (β := c) hP ht
    (by linarith) (by norm_num)
  have hmass : P c + (1 - a - 2 * c) / 2 ≤ P (1 - a - c) := by linarith
  have hp : 0 < P (1 - a - c) := by linarith
  obtain ⟨d, j, ρ, b, hd, hj, _, hbt, hpack, hlev⟩ := T3.prefixLev hP ht.le hp
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast (show 3 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h' hp.le]
  have hd₂ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₂ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have htypes : d = 1 ∧ j = 1 ∨ d = 1 ∧ j = 2 ∨ d = 2 ∧ j = 1 := by
    interval_cases d <;> interval_cases j <;> omega
  rcases htypes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h₄ := hlev 4 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h₅ := hlev 5 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hpack h₄ h₅
    rcases h₄ with h₄ | h₄
    · linarith
    rcases h₅ with h₅ | h₅ <;> linarith
  · have h₄ := hlev 4 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hpack h₄
    rcases h₄ with h₄ | h₄ <;> linarith
  · have h₄ := hlev 4 (by decide) (h6.mono fun n hn => by
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr (by omega),
        (ZMod.natCast_eq_zero_iff 4 2).mpr (by decide), zero_mul])
    norm_num at hpack h₄
    rcases h₄ with h₄ | h₄ <;> linarith

end Erdos361.Reciprocal
