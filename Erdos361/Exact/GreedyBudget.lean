module

public import Erdos361.UpperBound.GoodCoreTransfer
public import Mathlib.Order.Filter.AtTopBot.Basic
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith

/-!
# Prefix losses and empty complementary pairs

A maximum set above half has two costs relative to a maximum prefix
followed by one choice from each pair. The prefix may be smaller and
some pairs may be empty. Reflection bounds their combined cost by the
loss from allowing repeated summands in the prefix, plus the possible
midpoint. The bound is uniform in the endpoint.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- For even targets the midpoint can appear only in the distinct model.
For odd targets there is no midpoint term. -/
theorem greedy_budget_finite {n M : ℕ} {A : Finset ℕ}
    (hhalf : n / 2 ≤ M) (hM : M < n) (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A n)
    (hmax : A.card = intervalMaximumSize M n) :
    let E := n - M - 1
    intervalMaximumSize E n - (A ∩ Finset.Icc 1 E).card +
      ((Finset.Ioc E (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card ≤
      intervalMaximumSize E n - repetitionMaximum E n + (1 - n % 2) := by
  intro E
  have hpref : (A ∩ Finset.Icc 1 E).card ≤ intervalMaximumSize E n :=
    le_intervalMaximumSize Finset.inter_subset_right fun B hB =>
      ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans Finset.inter_subset_left))
  have hpair := outer_pairs (N := E) (by omega)
    (show A ⊆ Finset.Icc 1 (n - E - 1) by rwa [show n - E - 1 = M by omega]) ha
  have href := repetitionMaximum_le_intervalMaximumSize M n
  rw [repetitionMaximum_reflection hhalf hM] at href
  change M - n / 2 + repetitionMaximum E n ≤ intervalMaximumSize M n at href
  omega

/-- Every maximum set loses only o(n) prefix elements and pair choices in
total, uniformly over all integer endpoints from floor(n/2) through n-1. -/
theorem greedy_budget (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ M : ℕ, n / 2 ≤ M → M < n → ∀ A ⊆ Finset.Icc 1 M, Avoids A n →
      A.card = intervalMaximumSize M n →
      let E := n - M - 1
      ((intervalMaximumSize E n - (A ∩ Finset.Icc 1 E).card +
        ((Finset.Ioc E (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card : ℕ) : ℝ) ≤ ε * n := by
  obtain ⟨N, _, hN⟩ := intervalMaximumSize_le_repetitionMaximum_eventually (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop K] with n hn hk
  intro M hhalf hM A hA ha hmax E
  have hbudget := greedy_budget_finite hhalf hM hA ha hmax
  have hle := hbudget.trans (Nat.add_le_add_left (Nat.sub_le 1 (n % 2)) _)
  apply (Nat.cast_le (α := ℝ) |>.mpr hle).trans
  rw [Nat.cast_add, Nat.cast_sub (repetitionMaximum_le_intervalMaximumSize E n), Nat.cast_one]
  have hlarge := (div_lt_iff₀ hε).mp (hK.trans_le (Nat.cast_le.mpr hk))
  linarith [hN n hn E (by omega)]

end Erdos361.Reciprocal
