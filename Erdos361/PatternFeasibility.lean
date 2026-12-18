module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Int.Basic

/-!
# Eventual feasibility of patterns in gcd classes

After the congruence systems have been counted, each pattern has an integer
polynomial for each gcd class. A common bound on their natural roots determines
a tail on which the nonzero polynomials are exactly the feasible patterns.
-/

public section

namespace Erdos361

/-- The gcd class modulo `Q` determines the gcd with every divisor of `Q`. -/
theorem gcd_class_gcd (n : ℕ) {Q s : ℕ} (hs : s ∣ Q) :
    (n.gcd Q).gcd s = n.gcd s := by
  rw [Nat.gcd_assoc, Nat.gcd_eq_right hs]

/-- Evaluation at a natural base strictly larger than every coefficient's
absolute value detects the zero integer polynomial. The constant coefficient
must be a multiple of the base, so it vanishes and can be removed. -/
theorem eval_eq_zero_iff_of_coeff_bound (p : Polynomial ℤ) {n B : ℕ} (hn : B < n)
    (hB : ∀ j, (p.coeff j).natAbs ≤ B) : p.eval (n : ℤ) = 0 ↔ p = 0 := by
  have step (q : Polynomial ℤ) (hq : q.eval (n : ℤ) = 0)
      (hc : (q.coeff 0).natAbs ≤ B) : q.coeff 0 = 0 ∧ q.divX.eval (n : ℤ) = 0 := by
    have hsum : q.divX.eval (n : ℤ) * n + q.coeff 0 = 0 := by
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        using (congrArg (Polynomial.eval (n : ℤ)) (Polynomial.divX_mul_X_add q)).trans hq
    have hdiv : (n : ℤ) ∣ q.coeff 0 := by
      refine ⟨-q.divX.eval (n : ℤ), ?_⟩
      rw [mul_neg, mul_comm (n : ℤ)]
      omega
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simpa using hc.trans_lt hn)
    have hmul : q.divX.eval (n : ℤ) * n = 0 := by simpa [hzero] using hsum
    have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
    exact ⟨hzero, (mul_eq_zero.mp hmul).resolve_right hnz⟩
  constructor
  · intro hp
    ext j
    rw [Polynomial.coeff_zero]
    induction j generalizing p with
    | zero => exact (step p hp (hB 0)).1
    | succ j ih =>
      rw [← Polynomial.coeff_divX]
      exact ih p.divX (fun k => by simpa only [Polynomial.coeff_divX] using hB (k + 1))
        (step p hp (hB 0)).2
  · rintro rfl
    exact Polynomial.eval_zero

/-- If the number of realizations of each pattern is eventually its class
polynomial evaluated at `n`, then the nonzero class polynomials determine
feasibility uniformly over all the patterns for all sufficiently large `n`. -/
theorem eventually_feasible_iff_polynomial_ne_zero {α : Type*}
    (patterns : Finset α) {Q N : ℕ} (hQ : 0 < Q)
    (count : α → ℕ → ℕ) (poly : α → ℕ → Polynomial ℤ)
    (hcount : ∀ n ≥ N, ∀ a ∈ patterns,
      (count a n : ℤ) = (poly a (n.gcd Q)).eval (n : ℤ)) :
    ∃ M ≥ N, ∀ n ≥ M, ∀ a ∈ patterns,
      0 < count a n ↔ poly a (n.gcd Q) ≠ 0 := by
  classical
  let rootBound (a : α) (g : ℕ) := (poly a g).roots.toFinset.sup Int.toNat
  let bound := patterns.sup fun a => (Finset.range (Q + 1)).sup (rootBound a)
  refine ⟨max N (bound + 1), le_max_left .., ?_⟩
  intro n hn a ha
  have hval := hcount n ((le_max_left ..).trans hn) a ha
  constructor
  · intro hpos hzero
    rw [hzero, Polynomial.eval_zero] at hval
    omega
  · intro hpoly
    by_contra! hnonpos
    have hzero : count a n = 0 := Nat.eq_zero_of_le_zero hnonpos
    have hroot : (n : ℤ) ∈ (poly a (n.gcd Q)).roots :=
      (Polynomial.mem_roots hpoly).2 (by simpa [Polynomial.IsRoot, hzero] using hval.symm)
    have hnroot : n ≤ rootBound a (n.gcd Q) := by
      simpa [rootBound] using
        (Finset.le_sup (f := Int.toNat) (Multiset.mem_toFinset.mpr hroot))
    have hg : n.gcd Q ∈ Finset.range (Q + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.gcd_le_right n hQ))
    have hle : rootBound a (n.gcd Q) ≤ bound :=
      (Finset.le_sup (f := rootBound a) hg).trans (Finset.le_sup (f := fun b =>
        (Finset.range (Q + 1)).sup (rootBound b)) ha)
    omega

end Erdos361
