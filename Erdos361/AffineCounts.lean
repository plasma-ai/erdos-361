module

public import Erdos361.DiagonalCongruences
public import Erdos361.Homogenization
public import Erdos361.PatternFeasibility
public import Erdos361.SmithReduction
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Counts for affine congruence systems

Homogenizing an affine system adds a scalar coordinate. The affine fiber is
nonempty precisely when the augmented homogeneous count is the original
homogeneous count times the modulus. On each gcd class, this compares two
polynomials, and all sufficiently large evaluations detect polynomial equality.
-/

public section

namespace Erdos361

/-- A nonzero integer polynomial on each gcd class has only finitely many
natural roots. One cutoff works for every class. -/
private theorem eventually_eval_detects_zero (Q : ℕ) (hQ : 0 < Q)
    (p : ℕ → Polynomial ℤ) : ∃ N : ℕ, ∀ n ≥ N,
    (p (n.gcd Q)).eval (n : ℤ) = 0 ↔ p (n.gcd Q) = 0 := by
  classical
  let bound (g : ℕ) := (p g).roots.toFinset.sup Int.toNat
  refine ⟨(Finset.range (Q + 1)).sup bound + 1, ?_⟩
  intro n hn
  constructor
  · intro h
    by_contra hpoly
    have hr : (n : ℤ) ∈ (p (n.gcd Q)).roots := (Polynomial.mem_roots hpoly).mpr h
    have hle : n ≤ bound (n.gcd Q) := by
      simpa [bound] using Finset.le_sup (f := Int.toNat) (Multiset.mem_toFinset.mpr hr)
    have hg : n.gcd Q ∈ Finset.range (Q + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.gcd_le_right n hQ))
    exact (Nat.not_succ_le_self _ (hn.trans (hle.trans (Finset.le_sup (f := bound) hg))))
  · intro h
    rw [h, Polynomial.eval_zero]

/-- Gcd-class polynomial counts for a homogeneous system and its one-column
augmentation give gcd-class polynomial counts for the affine fiber. -/
theorem gcd_polynomial_count_of_homogenization (H K F : ℕ → ℕ)
    (hF : ∀ n > 0, F n = if K n = n * H n then H n else 0)
    (hH : ∃ Q : ℕ, 0 < Q ∧ ∃ p : ℕ → Polynomial ℤ, ∀ n > 0,
      (H n : ℤ) = (p (n.gcd Q)).eval (n : ℤ))
    (hK : ∃ Q : ℕ, 0 < Q ∧ ∃ p : ℕ → Polynomial ℤ, ∀ n > 0,
      (K n : ℤ) = (p (n.gcd Q)).eval (n : ℤ)) :
    ∃ Q N : ℕ, 0 < Q ∧ ∃ p : ℕ → Polynomial ℤ, ∀ n ≥ N,
      (F n : ℤ) = (p (n.gcd Q)).eval (n : ℤ) := by
  classical
  obtain ⟨d, hd, p, hp⟩ := hH
  obtain ⟨e, he, q, hq⟩ := hK
  let Q := d * e
  let a (g : ℕ) := p (g.gcd d)
  let b (g : ℕ) := q (g.gcd e)
  let diff (g : ℕ) := b g - Polynomial.X * a g
  have hQ : 0 < Q := Nat.mul_pos hd he
  obtain ⟨N, hN⟩ := eventually_eval_detects_zero Q hQ diff
  refine ⟨Q, max 1 N, hQ, fun g => if diff g = 0 then a g else 0, ?_⟩
  intro n hn
  have hnpos : 0 < n := (le_max_left 1 N).trans hn
  have ha : (H n : ℤ) = (a (n.gcd Q)).eval (n : ℤ) := by
    simpa only [a, Q, gcd_class_gcd n (dvd_mul_right d e)] using hp n hnpos
  have hb : (K n : ℤ) = (b (n.gcd Q)).eval (n : ℤ) := by
    simpa only [b, Q, gcd_class_gcd n (dvd_mul_left e d)] using hq n hnpos
  have htest : K n = n * H n ↔ diff (n.gcd Q) = 0 := by
    rw [← hN n ((le_max_right 1 N).trans hn)]
    simp only [diff, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      ← ha, ← hb, sub_eq_zero]
    exact_mod_cast Iff.rfl
  rw [hF n hnpos]
  by_cases h : K n = n * H n
  · simp [h, htest.mp h, ha]
  · simp [h, mt htest.mpr h]

/-- The homogeneous system has gcd-class polynomial counts for every positive
modulus. Smith diagonal coordinates separate its scalar fibers. -/
theorem homogeneous_count_polynomial {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ p : ℕ → Polynomial ℤ, ∀ n > 0,
      (Nat.card {x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = 0} : ℤ) =
        (p (n.gcd Q)).eval (n : ℤ) := by
  obtain ⟨s, hs⟩ := exists_diagonal_homogeneous_system A
  obtain ⟨Q, hQ, p, hp⟩ := exists_gcd_polynomial_pi_scalar_zero s
  refine ⟨Q, hQ, p, fun n hn => ?_⟩
  rw [Nat.card_congr (hs n).some]
  exact hp n hn

/-- The number of solutions to fixed integer affine congruences is eventually
an integer polynomial in the modulus on each gcd class. -/
theorem eventually_affine_count_polynomial {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℤ) (w : ι → ℤ) :
    ∃ Q N : ℕ, 0 < Q ∧ ∃ p : ℕ → Polynomial ℤ, ∀ n ≥ N,
      (Nat.card {x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = w i} : ℤ) =
        (p (n.gcd Q)).eval (n : ℤ) := by
  apply gcd_polynomial_count_of_homogenization _ _ _ _
    (homogeneous_count_polynomial A) (homogeneous_count_polynomial (augmentAffine A w))
  intro n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  exact card_affine_of_homogenized n A w

/-- A common period for every affine subsystem with at most `dimension`
variables and integer entries of absolute value at most `bound`. -/
@[expose] def affinePatternPeriod (dimension bound : ℕ) : ℕ :=
  (affineMinorBound (dimension + 1) bound).factorial

theorem affinePatternPeriod_pos (dimension bound : ℕ) : 0 < affinePatternPeriod dimension bound :=
  Nat.factorial_pos _

private theorem bounded_homogeneous_count_polynomial {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (dimension bound : ℕ) (hdim : Fintype.card κ ≤ dimension + 1)
    (hA : ∀ i j, (A i j).natAbs ≤ bound) : ∃ p : ℕ → Polynomial ℤ,
    (∀ g j, ((p g).coeff j).natAbs ≤ affineMinorBound (dimension + 1) bound) ∧
    ∀ n > 0, (Nat.card {x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = 0} : ℤ) =
      (p (n.gcd (affinePatternPeriod dimension bound))).eval (n : ℤ) := by
  obtain ⟨s, hsbd, hs⟩ := exists_bounded_diagonal_homogeneous_system A (dimension + 1) bound hdim hA
  have hdiv : (∏ i, if s i = 0 then 1 else (s i).natAbs) ∣ affinePatternPeriod dimension bound :=
    Nat.dvd_factorial (diagonal_period_pos s) hsbd
  obtain ⟨p, hpbd, hp⟩ := gcd_polynomial_pi_scalar_zero_of_dvd s hdiv
  refine ⟨p, fun g j => (hpbd g j).trans hsbd, fun n hn => ?_⟩
  rw [Nat.card_congr (hs n).some]
  exact hp n hn

/-- The affine count uses one bounded polynomial on each gcd class past a
cutoff that depends only on the column count and the entry bound. -/
theorem bounded_affine_count_polynomial {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (w : ι → ℤ) (dimension bound : ℕ) (hdim : Fintype.card κ ≤ dimension)
    (hA : ∀ i j, (A i j).natAbs ≤ bound) (hw : ∀ i, (w i).natAbs ≤ bound) :
    ∃ p : ℕ → Polynomial ℤ,
    (∀ g j, ((p g).coeff j).natAbs ≤ affineMinorBound (dimension + 1) bound) ∧
    ∀ n ≥ 1 + 2 * affineMinorBound (dimension + 1) bound,
      (Nat.card {x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = w i} : ℤ) =
        (p (n.gcd (affinePatternPeriod dimension bound))).eval (n : ℤ) := by
  classical
  let B := affineMinorBound (dimension + 1) bound
  have haug (i : ι) (j : Option κ) : (augmentAffine A w i j).natAbs ≤ bound := by
    cases j with
    | none => simpa [augmentAffine] using hw i
    | some j => exact hA i j
  obtain ⟨p, hpbd, hp⟩ := bounded_homogeneous_count_polynomial A dimension bound (by omega) hA
  obtain ⟨q, hqbd, hq⟩ := bounded_homogeneous_count_polynomial (augmentAffine A w) dimension bound
    (by simpa using Nat.succ_le_succ hdim) haug
  let diff (g : ℕ) := q g - Polynomial.X * p g
  have hdiff (g j : ℕ) : ((diff g).coeff j).natAbs ≤ 2 * B := by
    have hx : ((Polynomial.X * p g).coeff j).natAbs ≤ B := by
      cases j with
      | zero => simp
      | succ j => simpa only [Polynomial.coeff_X_mul] using hpbd g j
    change ((q g - Polynomial.X * p g).coeff j).natAbs ≤ 2 * B
    rw [Polynomial.coeff_sub, sub_eq_add_neg]
    have hy := (Int.natAbs_add_le ((q g).coeff j) (-((Polynomial.X * p g).coeff j)))
    rw [Int.natAbs_neg] at hy
    exact hy.trans (by simpa [two_mul] using Nat.add_le_add (hqbd g j) hx)
  refine ⟨fun g => if diff g = 0 then p g else 0, ?_, ?_⟩
  · intro g j
    change ((if diff g = 0 then p g else 0).coeff j).natAbs ≤ B
    split
    · exact hpbd g j
    · simp
  intro n hn
  change 1 + 2 * B ≤ n at hn
  have hnpos : 0 < n := by omega
  let _ : NeZero n := ⟨hnpos.ne'⟩
  let g := n.gcd (affinePatternPeriod dimension bound)
  have htest :
      Nat.card {x : Option κ → ZMod n //
        ∀ i, ∑ j, (augmentAffine A w i j : ZMod n) * x j = 0} =
          n * Nat.card {x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = 0} ↔
        diff g = 0 := by
    rw [← eval_eq_zero_iff_of_coeff_bound (diff g) (show 2 * B < n by omega) (hdiff g)]
    simp only [diff, g, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      ← hp n hnpos, ← hq n hnpos, sub_eq_zero]
    exact_mod_cast Iff.rfl
  change _ = (if diff g = 0 then p g else 0).eval (n : ℤ)
  rw [card_affine_of_homogenized n A w]
  split
  · rename_i h
    rw [ite_eq_left (htest.mp h)]
    exact hp n hnpos
  · rename_i h
    rw [ite_eq_right (mt htest.mpr h)]
    simp

end Erdos361
