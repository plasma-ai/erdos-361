module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Int.NatAbs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Bounded Smith diagonal products

A square minor of the size of the Smith diagonal is divisible by the product
of that diagonal. At least one such minor is nonzero, and its determinant is
bounded by the Leibniz formula.
-/

@[expose] public section

namespace Erdos361

open scoped Matrix

/-- A determinant bound for every square submatrix with at most `dimension`
rows and integer entries of absolute value at most `bound`. -/
def affineMinorBound (dimension bound : ℕ) : ℕ :=
  dimension.factorial * max 1 bound ^ dimension

theorem affineMinorBound_pos (dimension bound : ℕ) : 0 < affineMinorBound dimension bound :=
  Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.zero_lt_one.trans_le (le_max_left ..)) _)

private theorem natAbs_det_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℤ) (B : ℕ) (hA : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ (Fintype.card m).factorial * B ^ Fintype.card m := by
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm m, B ^ Fintype.card m := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.natAbs_mul]
      have hsign : (↑(Equiv.Perm.sign σ) : ℤ).natAbs = 1 := Int.units_natAbs _
      simp only [Int.cast_id, hsign, one_mul]
      change Int.natAbsHom (∏ i, A (σ i) i) ≤ _
      rw [map_prod]
      simpa using (Finset.prod_le_prod (fun i (_ : i ∈ Finset.univ) => hA (σ i) i))
    _ = _ := by simp [Fintype.card_perm]

private theorem exists_nonzero_row_minor {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (C : Matrix κ ι ℤ) (A : Matrix ι κ ℤ) (h : (C * A).det ≠ 0) :
    ∃ f : κ → ι, (A.submatrix f id).det ≠ 0 := by
  classical
  by_contra! hzero
  apply h
  have hrows : (C * A) = Matrix.of (fun i => ∑ j, C i j • A j) := by
    ext i k
    simp [Matrix.mul_apply, Finset.sum_apply, zsmul_eq_mul]
  rw [hrows]
  change Matrix.detRowAlternating.toMultilinearMap (fun i => ∑ j, C i j • A j) = 0
  rw [MultilinearMap.map_sum]
  apply Finset.sum_eq_zero
  intro f _
  rw [MultilinearMap.map_smul_univ]
  change (∏ i, C i (f i)) * (A.submatrix f id).det = 0
  rw [hzero, mul_zero]

private theorem exists_nonzero_column_minor {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix κ ι ℤ) (C : Matrix ι κ ℤ) (h : (A * C).det ≠ 0) :
    ∃ g : κ → ι, (A.submatrix id g).det ≠ 0 := by
  have ht : (Cᵀ * Aᵀ).det ≠ 0 := by
    rwa [← Matrix.transpose_mul, Matrix.det_transpose]
  obtain ⟨g, hg⟩ := exists_nonzero_row_minor Cᵀ Aᵀ ht
  refine ⟨g, ?_⟩
  have heq : Aᵀ.submatrix g id = (A.submatrix id g)ᵀ := rfl
  rwa [heq, Matrix.det_transpose] at hg

/-- For a Smith basis of the integer span of the rows, the product of the
absolute diagonal entries is bounded in terms of column count and entry size. -/
theorem smith_diagonal_product_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) {r dimension bound : ℕ}
    (snf : Module.Basis.SmithNormalForm (Submodule.span ℤ (Set.range A)) κ r)
    (hdimension : Fintype.card κ ≤ dimension) (hA : ∀ i j, (A i j).natAbs ≤ bound) :
    ∏ i, (snf.a i).natAbs ≤ affineMinorBound dimension bound := by
  classical
  let N := Submodule.span ℤ (Set.range A)
  let D : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal snf.a
  let B : Matrix (Fin r) κ ℤ := Matrix.of fun i => snf.bM (snf.f i)
  let F : Matrix κ (Fin r) ℤ := Matrix.of fun j i =>
    snf.bM.repr (Pi.single j 1) (snf.f i)
  have hB (i k : Fin r) : (B * F) i k = if i = k then 1 else 0 := by
    have h := congrArg (snf.bM.coord (snf.f k))
      ((Pi.basisFun ℤ κ).sum_repr (snf.bM (snf.f i)))
    rw [map_sum] at h
    simp only [map_smul, Module.Basis.coord_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      Module.Basis.repr_self, Finsupp.single_apply, snf.f.injective.eq_iff] at h
    simp only [zsmul_eq_mul] at h
    simpa [B, F, Matrix.mul_apply, eq_comm] using h
  have hBF : B * F = 1 := by
    ext i j
    simpa [Matrix.one_apply] using hB i j
  have hbasis (i : Fin r) : ∃ e : ι → ℤ, ∑ j, e j • A j = (snf.bN i : κ → ℤ) :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (snf.bN i).property
  choose e he using hbasis
  let E : Matrix (Fin r) ι ℤ := Matrix.of e
  let P : Matrix (Fin r) κ ℤ := Matrix.of fun i => (snf.bN i : κ → ℤ)
  have hDB : D * B = P := by
    ext i j
    rw [show D = Matrix.diagonal snf.a from rfl, Matrix.diagonal_mul]
    simp [P, B, snf.snf, zsmul_eq_mul]
  have hEA : E * A = P := by
    ext i j
    have h := congrArg (fun x : κ → ℤ => x j) (he i)
    simp only [Finset.sum_apply, Pi.smul_apply] at h
    simpa only [E, P, Matrix.of_apply, Matrix.mul_apply, zsmul_eq_mul, Int.cast_id] using h
  have hD : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ hi
    exact (snf.bN.ne_zero i) (Subtype.ext (by simpa [hi] using snf.snf i))
  have hEAF : ((E * A) * F).det ≠ 0 := by
    rwa [hEA, ← hDB, Matrix.mul_assoc, hBF, Matrix.mul_one]
  obtain ⟨g, hg⟩ := exists_nonzero_column_minor (E * A) F hEAF
  have hg' : (E * A.submatrix id g).det ≠ 0 := by
    simpa [Matrix.submatrix_mul _ _ id id g Function.bijective_id] using hg
  obtain ⟨f, hf⟩ := exists_nonzero_row_minor E (A.submatrix id g) hg'
  change (A.submatrix f g).det ≠ 0 at hf
  let C : Matrix ι (Fin r) ℤ := Matrix.of fun i => snf.bN.repr ⟨A i, Submodule.subset_span
    (Set.mem_range_self i)⟩
  have hAeq : A = C * (D * B) := by
    rw [hDB]
    ext i j
    have h := congrArg (fun x : N => (x : κ → ℤ) j)
      (snf.bN.sum_repr ⟨A i, Submodule.subset_span (Set.mem_range_self i)⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply] at h
    simpa only [C, P, Matrix.of_apply, Matrix.mul_apply, zsmul_eq_mul, Int.cast_id] using h.symm
  have hminor : A.submatrix f g = C.submatrix f id * D * B.submatrix id g := by
    conv_lhs => rw [hAeq, Matrix.submatrix_mul _ _ f id g Function.bijective_id,
      Matrix.submatrix_mul _ _ id id g Function.bijective_id, Matrix.submatrix_id_id,
      ← Matrix.mul_assoc]
  have hdvd : D.det.natAbs ∣ (A.submatrix f g).det.natAbs := by
    rw [hminor, Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hr : r ≤ dimension := by
    simpa using (Fintype.card_le_of_injective snf.f snf.f.injective).trans hdimension
  calc
    ∏ i, (snf.a i).natAbs = D.det.natAbs := by
      rw [Matrix.det_diagonal]
      exact (map_prod Int.natAbsHom _ _).symm
    _ ≤ (A.submatrix f g).det.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hf) hdvd
    _ ≤ r.factorial * max 1 bound ^ r := by
      simpa using natAbs_det_le (A.submatrix f g) (max 1 bound) fun i j =>
        (hA (f i) (g j)).trans (le_max_right ..)
    _ ≤ affineMinorBound dimension bound :=
      Nat.mul_le_mul (Nat.factorial_le hr) (pow_le_pow_right₀ (le_max_left ..) hr)

end Erdos361
