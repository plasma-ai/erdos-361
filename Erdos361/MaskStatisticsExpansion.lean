module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Erdos361.MaskStatisticsMoments

/-!
# Finite trigonometric expansions of phase masks

The group algebra on integer weight vectors represents trigonometric polynomials
in finitely many circle coordinates. Evaluation is an algebra homomorphism, so
finite sums, products and complements of coordinate polynomials retain finite
support. On a cyclic orbit each weight vector gives a single cyclic frequency.
-/

@[expose] public section

namespace Erdos361

open Finset

variable {ι : Type*} [Fintype ι]

/-- The character on integer weight vectors given by a vector of phases. -/
noncomputable def torusMonomial (z : ι → UnitAddCircle) :
    Multiplicative (ι → ℤ) →* ℂ where
  toFun k := ∏ i, fourier (k.toAdd i) (z i)
  map_one' := by
    change (∏ i, fourier 0 (z i)) = 1
    simp
  map_mul' a b := by
    change (∏ i, fourier (a.toAdd i + b.toAdd i) (z i)) = _
    simp_rw [fourier_add, prod_mul_distrib]

/-- Evaluate a finite trigonometric polynomial at a vector of phases. -/
noncomputable def torusEval (z : ι → UnitAddCircle) :
    AddMonoidAlgebra ℂ (ι → ℤ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (ι → ℤ) (torusMonomial z)

/-- Embed the finite Fourier coefficients of a single coordinate into the
group algebra of integer weight vectors. -/
noncomputable def coordinatePolynomial (i : ι) (coeff : ℤ →₀ ℂ) :
    AddMonoidAlgebra ℂ (ι → ℤ) := by
  classical
  exact ∑ k ∈ coeff.support, AddMonoidAlgebra.single (Pi.single i k) (coeff k)

@[simp] theorem torusEval_coordinatePolynomial (z : ι → UnitAddCircle)
    (i : ι) (coeff : ℤ →₀ ℂ) :
    torusEval z (coordinatePolynomial i coeff) =
      ∑ k ∈ coeff.support, coeff k * fourier k (z i) := by
  classical
  unfold coordinatePolynomial
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  simp only [torusEval, AddMonoidAlgebra.lift_single, smul_eq_mul]
  congr 1
  change (∏ j, fourier ((Pi.single i k : ι → ℤ) j) (z j)) = _
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- An integer frequency on the sampled circle grid is the cyclic character
of the corresponding residue. -/
theorem fourier_int_grid {n : ℕ} [NeZero n] (k : ℤ) (x : ZMod n) :
    fourier k (ZMod.toAddCircle x) = ZMod.stdAddChar ((k : ZMod n) * x) := by
  rw [fourier_apply, ZMod.stdAddChar_apply]
  change (AddCircle.toCircle (k • ZMod.toAddCircle x) : ℂ) =
    (AddCircle.toCircle (ZMod.toAddCircle ((k : ZMod n) * x)) : ℂ)
  rw [← map_zsmul, zsmul_eq_mul]

omit [Fintype ι] in
private theorem prod_grid {n : ℕ} [NeZero n] (s : Finset ι) (k : ι → ℤ)
    (η : ι → ZMod n) (x : ZMod n) :
    (∏ i ∈ s, fourier (k i) (ZMod.toAddCircle (η i * x))) =
      ZMod.stdAddChar ((∑ i ∈ s, (k i : ZMod n) * η i) * x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, ih, fourier_int_grid, add_mul,
      AddChar.map_add_eq_mul, mul_assoc]

/-- Sampling the torus polynomial along a cyclic orbit gives a finite cyclic
polynomial with the original coefficients and the orbit's linear frequencies. -/
theorem torusEval_cyclic {n : ℕ} [NeZero n] (p : AddMonoidAlgebra ℂ (ι → ℤ))
    (η : ι → ZMod n) (x : ZMod n) :
    torusEval (fun i => ZMod.toAddCircle (η i * x)) p =
      trigPolynomial (fun k : p.coeff.support => p.coeff k)
        (fun k => ∑ i, ((k.val i : ℤ) : ZMod n) * η i) x := by
  classical
  unfold torusEval trigPolynomial
  rw [AddMonoidAlgebra.lift_apply']
  simp only [Finsupp.sum, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← Finset.sum_attach]
  apply sum_congr rfl
  intro k _
  congr 1
  exact prod_grid univ _ η x

end Erdos361
