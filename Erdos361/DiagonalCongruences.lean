module

public import Erdos361.CyclicFiber
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Erdos361.PatternFeasibility
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Coeff

public section

namespace Erdos361

/-- Independent scalar congruences have the product of the individual solution counts. -/
theorem card_pi_scalar_fiber {ι : Type*} [Fintype ι] (n : ℕ) [NeZero n] (s b : ι → ℤ) :
    Nat.card ((i : ι) → {x : ZMod n // (s i : ZMod n) * x = b i}) =
      ∏ i, if (n.gcd (s i).natAbs : ℤ) ∣ b i then n.gcd (s i).natAbs else 0 := by
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_eq_fintype_card, card_scalar_fiber]

theorem diagonal_period_pos {ι : Type*} [Fintype ι] (s : ι → ℤ) :
    0 < ∏ i, if s i = 0 then 1 else (s i).natAbs := by
  classical
  apply Finset.prod_pos
  intro i _
  by_cases h : s i = 0 <;> simp [h, Int.natAbs_pos]

/-- Every multiple of the diagonal period gives polynomial counts on its gcd
classes. The coefficients of these monomials are bounded by the period. -/
theorem gcd_polynomial_pi_scalar_zero_of_dvd {ι : Type*} [Fintype ι] (s : ι → ℤ) {Q : ℕ}
    (hQ : (∏ i, if s i = 0 then 1 else (s i).natAbs) ∣ Q) :
    ∃ p : ℕ → Polynomial ℤ,
      (∀ g j, ((p g).coeff j).natAbs ≤ ∏ i, if s i = 0 then 1 else (s i).natAbs) ∧
      ∀ n > 0, (Nat.card ((i : ι) → {x : ZMod n // (s i : ZMod n) * x = 0}) : ℤ) =
        (p (n.gcd Q)).eval (n : ℤ) := by
  classical
  let period (i : ι) := if s i = 0 then 1 else (s i).natAbs
  let coeff (g : ℕ) (i : ι) := if s i = 0 then 1 else g.gcd (s i).natAbs
  let deg (i : ι) : ℕ := if s i = 0 then 1 else 0
  let p (g : ℕ) : Polynomial ℤ := Polynomial.C (↑(∏ i, coeff g i) : ℤ) * Polynomial.X ^ ∑ i, deg i
  refine ⟨p, ?_, ?_⟩
  · intro g j
    dsimp only [p]
    rw [Polynomial.coeff_C_mul_X_pow]
    split
    · rw [Int.natAbs_natCast]
      apply Finset.prod_le_prod
      intro i _
      by_cases h : s i = 0
      · simp [coeff, h]
      · simp [coeff, h, Nat.gcd_le_right _ (Int.natAbs_pos.mpr h)]
    · simp
  intro n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  have hcount := card_pi_scalar_fiber n s (fun _ => 0)
  rw [Int.cast_zero] at hcount
  simp only [dvd_zero, ite_true] at hcount
  have hp (g : ℕ) : p g = ∏ i, Polynomial.C (coeff g i : ℤ) * Polynomial.X ^ deg i := by
    simp only [p, Finset.prod_mul_distrib, ← map_prod, Nat.cast_prod,
      Finset.prod_pow_eq_pow_sum]
  rw [hcount, Nat.cast_prod, hp, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : s i = 0
  · simp [coeff, deg, h]
  · have hdiv : (s i).natAbs ∣ Q := by
      have hi := (Finset.dvd_prod_of_mem period (Finset.mem_univ i)).trans hQ
      simpa [period, h] using hi
    simp [coeff, deg, h, gcd_class_gcd n hdiv]

/-- For a diagonal homogeneous congruence system, the number of solutions is
an integer polynomial in the modulus on each gcd class. Each zero coefficient
contributes a free variable, hence a factor of the polynomial variable. -/
theorem exists_gcd_polynomial_pi_scalar_zero {ι : Type*} [Fintype ι] (s : ι → ℤ) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ p : ℕ → Polynomial ℤ, ∀ n : ℕ, 0 < n →
      (Nat.card ((i : ι) → {x : ZMod n // (s i : ZMod n) * x = 0}) : ℤ) =
        (p (n.gcd Q)).eval (n : ℤ) := by
  let Q := ∏ i, if s i = 0 then 1 else (s i).natAbs
  obtain ⟨p, _, hp⟩ := gcd_polynomial_pi_scalar_zero_of_dvd s (Q := Q) (dvd_refl Q)
  exact ⟨Q, diagonal_period_pos s, p, hp⟩

end Erdos361
