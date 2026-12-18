module

public import Erdos361.CommonPeriod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact Boolean patterns from intersections of equalities

A candidate realizes a pattern when all its required tests hold and all its
excluded tests fail. Inclusion-exclusion expresses the number of realizations
as an alternating sum of counts of intersections of tests.
-/

@[expose] public section

namespace Erdos361

variable {ι X : Type*}

/-- Candidates satisfying all the tests in `positive`. -/
noncomputable def equalityRealizers (xs : Finset X) (holds : ι → X → Prop)
    (positive : Finset ι) : Finset X := by
  classical
  exact xs.filter fun x => ∀ i ∈ positive, holds i x

/-- Candidates satisfying every positive test and none of the negative tests. -/
noncomputable def patternRealizers (xs : Finset X) (holds : ι → X → Prop)
    (positive negative : Finset ι) : Finset X := by
  classical
  exact xs.filter fun x => (∀ i ∈ positive, holds i x) ∧ ∀ i ∈ negative, ¬ holds i x

private theorem indicator_no_test (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (if ∀ i ∈ s, ¬ p i then (1 : ℤ) else 0) =
      ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * (if ∀ i ∈ t, p i then 1 else 0) := by
  classical
  have one_sub (i : ι) : (1 : ℤ) - (if p i then 1 else 0) = (if ¬ p i then 1 else 0) := by
    by_cases h : p i <;> simp [h]
  simpa only [one_sub, Finset.prod_const_one, mul_one, Finset.prod_boole] using
    Finset.prod_sub (fun _ : ι => (1 : ℤ)) (fun i => if p i then 1 else 0) s

/-- Exact realization counts from the counts obtained by requiring only equalities. -/
theorem patternRealizers_card [DecidableEq ι] (xs : Finset X) (holds : ι → X → Prop)
    (positive negative : Finset ι) :
    ((patternRealizers xs holds positive negative).card : ℤ) =
      ∑ t ∈ negative.powerset, (-1 : ℤ) ^ t.card *
        (equalityRealizers xs holds (positive ∪ t)).card := by
  classical
  unfold patternRealizers equalityRealizers
  simp_rw [Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i ∈ positive, holds i x
  · simpa only [Finset.mem_union, or_imp, forall_and, eq_true h, true_and] using
      indicator_no_test negative (fun i => holds i x)
  · simp [Finset.mem_union, or_imp, forall_and, h]

/-- If each intersection of tests has eventual gcd-class polynomial counts,
all exact Boolean patterns have such counts with one common period and cutoff.
For larger inputs an exact pattern occurs precisely on classes where its
polynomial is nonzero. -/
theorem eventually_pattern_polynomials {Y : ℕ → Type*} [DecidableEq ι]
    (tests : Finset ι) (xs : (n : ℕ) → Finset (Y n)) (holds : (n : ℕ) → ι → Y n → Prop)
    (heq : ∀ a ∈ tests.powerset, ∃ Q N : ℕ, 0 < Q ∧ ∃ p : ℕ → Polynomial ℤ, ∀ n ≥ N,
      ((equalityRealizers (xs n) (holds n) a).card : ℤ) = (p (n.gcd Q)).eval (n : ℤ)) :
    ∃ Q N : ℕ, 0 < Q ∧ ∃ p : Finset ι → ℕ → Polynomial ℤ, ∀ n ≥ N, ∀ a ∈ tests.powerset,
      ((patternRealizers (xs n) (holds n) a (tests \ a)).card : ℤ) = (p a (n.gcd Q)).eval (n : ℤ) ∧
      ((patternRealizers (xs n) (holds n) a (tests \ a)).Nonempty ↔ p a (n.gcd Q) ≠ 0) := by
  classical
  obtain ⟨Q, N, hQ, interPoly, hcounts⟩ := common_gcd_polynomials tests.powerset
    (fun a n => (equalityRealizers (xs n) (holds n) a).card) heq
  let poly (a : Finset ι) (g : ℕ) :=
    ∑ t ∈ (tests \ a).powerset, (-1 : Polynomial ℤ) ^ t.card * interPoly (a ∪ t) g
  have hpoly (n : ℕ) (hn : N ≤ n) (a : Finset ι) (ha : a ∈ tests.powerset) :
      ((patternRealizers (xs n) (holds n) a (tests \ a)).card : ℤ) =
        (poly a (n.gcd Q)).eval (n : ℤ) := by
    rw [patternRealizers_card]
    simp only [poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_one]
    apply Finset.sum_congr rfl
    intro t ht
    have hsub : a ∪ t ⊆ tests := Finset.union_subset (Finset.mem_powerset.mp ha)
      ((Finset.mem_powerset.mp ht).trans Finset.sdiff_subset)
    rw [hcounts n hn (a ∪ t) (Finset.mem_powerset.mpr hsub)]
  obtain ⟨M, hM, hfeasible⟩ := eventually_feasible_iff_polynomial_ne_zero tests.powerset hQ
    (fun a n => (patternRealizers (xs n) (holds n) a (tests \ a)).card) poly hpoly
  refine ⟨Q, M, hQ, poly, ?_⟩
  intro n hn a ha
  exact ⟨hpoly n (hM.trans hn) a ha, Finset.card_pos.symm.trans (hfeasible n hn a ha)⟩

end Erdos361
