module

public import Erdos361.BooleanPatterns
public import Erdos361.AffineCounts
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Feasibility of Boolean patterns of affine congruences

A pattern specifies which of finitely many affine congruences hold. Each
intersection of equalities is another affine system, obtained by retaining
precisely its required rows.
-/

@[expose] public section

namespace Erdos361

variable {ι κ : Type*} [Fintype κ]

/-- All assignments of a positive modulus. Only these moduli enter the eventual count. -/
private noncomputable def assignments (κ : Type*) [Fintype κ] (n : ℕ) : Finset (κ → ZMod n) := by
  classical
  by_cases hn : n = 0
  · exact ∅
  · letI : NeZero n := ⟨hn⟩
    exact Finset.univ

private def holdsRow (A : Matrix ι κ ℤ) (w : ι → ℤ) (n : ℕ) (i : ι) (x : κ → ZMod n) : Prop :=
  ∑ j, (A i j : ZMod n) * x j = w i

private lemma card_row_intersection (A : Matrix ι κ ℤ) (w : ι → ℤ) (a : Finset ι)
    (n : ℕ) (hn : 0 < n) :
    (equalityRealizers (assignments κ n) (holdsRow A w n) a).card =
      Nat.card {x : κ → ZMod n // ∀ i : ↥a, ∑ j, (A i j : ZMod n) * x j = w i} := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold equalityRealizers
  simp [assignments, hn.ne', holdsRow]

private lemma realizes_rows_iff [DecidableEq ι] (A : Matrix ι κ ℤ) (w : ι → ℤ)
    (tests a : Finset ι) (ha : a ⊆ tests) (n : ℕ) (hn : 0 < n) :
    (patternRealizers (assignments κ n) (holdsRow A w n) a (tests \ a)).Nonempty ↔
      ∃ x : κ → ZMod n, ∀ i ∈ tests, (∑ j, (A i j : ZMod n) * x j = w i) ↔ i ∈ a := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  simp only [patternRealizers, Finset.filter_nonempty_iff, assignments, dite_eq_right hn.ne',
    Finset.mem_univ, true_and, Finset.mem_sdiff, holdsRow]
  constructor
  · rintro ⟨x, hpos, hneg⟩
    refine ⟨x, fun i hi => ⟨?_, hpos i⟩⟩
    intro heq
    by_contra hnot
    exact hneg i ⟨hi, hnot⟩ heq
  · rintro ⟨x, hx⟩
    exact ⟨x, fun i hi => (hx i (ha hi)).2 hi, fun i hi h => hi.2 ((hx i hi.1).1 h)⟩

/-- For a fixed finite list of integer affine forms, the truth patterns that can
be realized modulo `n` depend only on `gcd(n,Q)` for all sufficiently large `n`.
The same period and cutoff work for every pattern. -/
theorem eventually_affine_pattern_feasibility [Fintype ι] (A : Matrix ι κ ℤ) (w : ι → ℤ) :
    ∃ Q N : ℕ, 0 < Q ∧ ∃ feasible : Finset ι → ℕ → Prop, ∀ n ≥ N, ∀ a : Finset ι,
      (∃ x : κ → ZMod n, ∀ i, i ∈ a ↔ ∑ j, (A i j : ZMod n) * x j = (w i : ZMod n)) ↔
        feasible a (n.gcd Q) := by
  classical
  have heq (a : Finset ι) : ∃ Q N : ℕ, 0 < Q ∧ ∃ p : ℕ → Polynomial ℤ, ∀ n ≥ N,
      ((equalityRealizers (assignments κ n) (holdsRow A w n) a).card : ℤ) =
        (p (n.gcd Q)).eval (n : ℤ) := by
    obtain ⟨Q, N, hQ, p, hp⟩ := eventually_affine_count_polynomial
      (fun (i : ↥a) (j : κ) => A i j) (fun i : ↥a => w i)
    refine ⟨Q, max N 1, hQ, p, fun n hn => ?_⟩
    rw [card_row_intersection A w a n ((le_max_right N 1).trans hn)]
    exact hp n ((le_max_left N 1).trans hn)
  obtain ⟨Q, N, hQ, p, hp⟩ := eventually_pattern_polynomials Finset.univ (assignments κ)
    (holdsRow A w) (fun a _ => heq a)
  refine ⟨Q, max N 1, hQ, fun a g => p a g ≠ 0, ?_⟩
  intro n hn a
  have hpat := (hp n ((le_max_left N 1).trans hn) a (by simp)).2
  rw [realizes_rows_iff A w Finset.univ a (Finset.subset_univ _) n ((le_max_right N 1).trans hn)] at hpat
  simpa only [Finset.mem_univ, forall_const, iff_comm (a := _ = _)] using hpat

/-- A cutoff for every affine truth pattern with the indicated upper bounds
on the number of rows, the dimension, and the absolute values of entries. -/
def affinePatternCutoff (rows dimension bound : ℕ) : ℕ :=
  1 + max 2 (2 ^ rows) * affineMinorBound (dimension + 1) bound

theorem affinePatternCutoff_pos (rows dimension bound : ℕ) :
    0 < affinePatternCutoff rows dimension bound := by
  unfold affinePatternCutoff
  omega

/-- In the tail given by the explicit cutoff, realizability of each affine
truth pattern depends only on the gcd with the explicit period. -/
theorem bounded_affine_pattern_feasibility [Fintype ι] (A : Matrix ι κ ℤ) (w : ι → ℤ)
    (rows dimension bound : ℕ) (hrows : Fintype.card ι ≤ rows)
    (hdim : Fintype.card κ ≤ dimension) (hA : ∀ i j, (A i j).natAbs ≤ bound)
    (hw : ∀ i, (w i).natAbs ≤ bound) :
    ∃ feasible : Finset ι → ℕ → Prop, ∀ n ≥ affinePatternCutoff rows dimension bound,
      ∀ a : Finset ι,
      (∃ x : κ → ZMod n, ∀ i, i ∈ a ↔ ∑ j, (A i j : ZMod n) * x j = (w i : ZMod n)) ↔
        feasible a (n.gcd (affinePatternPeriod dimension bound)) := by
  classical
  let Q := affinePatternPeriod dimension bound
  let B := affineMinorBound (dimension + 1) bound
  have heq (a : Finset ι) : ∃ p : ℕ → Polynomial ℤ,
      (∀ g j, ((p g).coeff j).natAbs ≤ B) ∧ ∀ n ≥ 1 + 2 * B,
      ((equalityRealizers (assignments κ n) (holdsRow A w n) a).card : ℤ) =
        (p (n.gcd Q)).eval (n : ℤ) := by
    obtain ⟨p, hbd, hp⟩ := bounded_affine_count_polynomial
      (fun (i : ↥a) (j : κ) => A i j) (fun i : ↥a => w i) dimension bound hdim
      (fun i j => hA i j) (fun i => hw i)
    refine ⟨p, hbd, fun n hn => ?_⟩
    rw [card_row_intersection A w a n (by omega)]
    exact hp n hn
  choose interPoly hinterBound hcounts using heq
  let poly (a : Finset ι) (g : ℕ) :=
    ∑ t ∈ (Finset.univ \ a).powerset, Polynomial.C ((-1 : ℤ) ^ t.card) * interPoly (a ∪ t) g
  have hbound (a : Finset ι) (g j : ℕ) : ((poly a g).coeff j).natAbs ≤ 2 ^ rows * B := by
    dsimp only [poly]
    rw [Polynomial.finsetSum_coeff]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ (Finset.univ \ a).powerset, B := by
        apply Finset.sum_le_sum
        intro t _
        rw [Polynomial.coeff_C_mul, Int.natAbs_mul, Int.natAbs_pow]
        simpa using hinterBound (a ∪ t) g j
      _ = (Finset.univ \ a).powerset.card * B := by simp
      _ ≤ 2 ^ rows * B := by
        rw [Finset.card_powerset]
        apply Nat.mul_le_mul_right
        apply pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
        exact (Finset.card_le_card Finset.sdiff_subset).trans (by simpa using hrows)
  refine ⟨fun a g => poly a g ≠ 0, ?_⟩
  intro n hn a
  change 1 + max 2 (2 ^ rows) * B ≤ n at hn
  have hncut : 1 + 2 * B ≤ n :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right B (le_max_left ..)) 1).trans hn
  have hnroot : 2 ^ rows * B < n := by
    have h := Nat.mul_le_mul_right B (le_max_right 2 (2 ^ rows))
    omega
  have hpoly : ((patternRealizers (assignments κ n) (holdsRow A w n) a
      (Finset.univ \ a)).card : ℤ) = (poly a (n.gcd Q)).eval (n : ℤ) := by
    rw [patternRealizers_card]
    simp only [poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    apply Finset.sum_congr rfl
    intro t _
    rw [hcounts (a ∪ t) n hncut]
  have hzero : (patternRealizers (assignments κ n) (holdsRow A w n) a
      (Finset.univ \ a)).card = 0 ↔ poly a (n.gcd Q) = 0 := by
    rw [← eval_eq_zero_iff_of_coeff_bound (poly a (n.gcd Q)) hnroot (hbound a (n.gcd Q)), ← hpoly]
    exact_mod_cast Iff.rfl
  have hpat := Finset.card_pos.symm.trans (Nat.pos_iff_ne_zero.trans (not_congr hzero))
  rw [realizes_rows_iff A w Finset.univ a (Finset.subset_univ _) n (by omega)] at hpat
  simpa only [Finset.mem_univ, forall_const, iff_comm (a := _ = _)] using hpat

end Erdos361
