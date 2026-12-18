module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Erdos361.BoundedDeterminants
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.StdBasis

/-!
# Diagonal reduction of homogeneous congruences

An assignment modulo `n` gives the values of a linear form on the standard
basis of the integer lattice. The rows impose vanishing on their span. In a
Smith basis of that span each coordinate satisfies one scalar congruence.
The same integer diagonal works for every modulus.
-/

public section

namespace Erdos361

private noncomputable def smithDiagonal {κ : Type*} {N : Submodule ℤ (κ → ℤ)} {r : ℕ}
    (snf : Module.Basis.SmithNormalForm N κ r) : κ → ℤ :=
  Function.extend snf.f snf.a (fun _ => 0)

private theorem diagonal_homogeneous_system_of_smith {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℤ) {r : ℕ}
    (snf : Module.Basis.SmithNormalForm (Submodule.span ℤ (Set.range A)) κ r) :
    ∀ n : ℕ, Nonempty
      ({x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = 0} ≃
        ((j : κ) → {z : ZMod n // (smithDiagonal snf j : ZMod n) * z = 0})) := by
  classical
  let rows := Submodule.span ℤ (Set.range A)
  let standard := Pi.basisFun ℤ κ
  let s := smithDiagonal snf
  have hs (i : Fin r) : s (snf.f i) = snf.a i := snf.f.injective.extend_apply _ _ i
  intro n
  let e := (standard.constr (M' := ZMod n) ℤ).trans (snf.bM.constr ℤ).symm
  refine ⟨(e.toEquiv.subtypeEquiv ?_).trans Equiv.subtypePiEquivPi⟩
  intro x
  let L := standard.constr (M' := ZMod n) ℤ x
  have hL (i : ι) : L (A i) = ∑ j, (A i j : ZMod n) * x j := by
    simp [L, standard, Module.Basis.constr_apply_fintype, zsmul_eq_mul]
  have he (j : κ) : e x j = L (snf.bM j) := rfl
  change (∀ i, ∑ j, (A i j : ZMod n) * x j = 0) ↔ ∀ j, (s j : ZMod n) * e x j = 0
  simp_rw [← hL]
  have hrows : (∀ i, L (A i) = 0) ↔ rows ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    constructor
    · rintro h _ ⟨i, rfl⟩
      exact h i
    · intro h i
      exact h (Set.mem_range_self i)
  rw [hrows]
  have hdiag (i : Fin r) : L (snf.bN i) = (s (snf.f i) : ZMod n) * e x (snf.f i) := by
    rw [snf.snf, map_smul, zsmul_eq_mul, hs, he]
  constructor
  · intro h j
    by_cases hj : ∃ i, snf.f i = j
    · obtain ⟨i, rfl⟩ := hj
      exact (hdiag i).symm.trans (h (snf.bN i).property)
    · simp [s, smithDiagonal, Function.extend_apply' _ _ _ hj]
  · intro h
    have hz : L.comp rows.subtype = 0 := by
      apply snf.bN.ext
      intro i
      change L (snf.bN i : κ → ℤ) = 0
      exact (hdiag i).trans (h (snf.f i))
    intro y hy
    exact congrArg (fun g : rows →ₗ[ℤ] ZMod n => g ⟨y, hy⟩) hz

/-- The solutions to an integer matrix's homogeneous congruences are in
bijection with independent scalar kernels. Zero diagonal entries encode the
free coordinates. -/
theorem exists_diagonal_homogeneous_system {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℤ) : ∃ s : κ → ℤ, ∀ n : ℕ, Nonempty
      ({x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = 0} ≃
        ((j : κ) → {z : ZMod n // (s j : ZMod n) * z = 0})) := by
  let rows := Submodule.span ℤ (Set.range A)
  obtain ⟨r, snf⟩ := rows.smithNormalForm (Pi.basisFun ℤ κ)
  exact ⟨smithDiagonal snf, diagonal_homogeneous_system_of_smith A snf⟩

/-- The fixed Smith diagonal can be chosen with bounded product of its
nonzero absolute entries. -/
theorem exists_bounded_diagonal_homogeneous_system {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (dimension bound : ℕ) (hdim : Fintype.card κ ≤ dimension)
    (hA : ∀ i j, (A i j).natAbs ≤ bound) : ∃ s : κ → ℤ,
    (∏ j, if s j = 0 then 1 else (s j).natAbs) ≤ affineMinorBound dimension bound ∧
    ∀ n : ℕ, Nonempty
      ({x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = 0} ≃
        ((j : κ) → {z : ZMod n // (s j : ZMod n) * z = 0})) := by
  classical
  let rows := Submodule.span ℤ (Set.range A)
  obtain ⟨r, snf⟩ := rows.smithNormalForm (Pi.basisFun ℤ κ)
  let s := smithDiagonal snf
  refine ⟨s, ?_, diagonal_homogeneous_system_of_smith A snf⟩
  have hprod : (∏ j, if s j = 0 then 1 else (s j).natAbs) = ∏ i, (snf.a i).natAbs := by
    rw [← Finset.prod_subset (Finset.image_subset_iff.mpr (by simp) :
      Finset.univ.image snf.f ⊆ Finset.univ)]
    · rw [Finset.prod_image snf.f.injective.injOn]
      apply Finset.prod_congr rfl
      intro i _
      have ha : snf.a i ≠ 0 := by
        intro hzero
        exact snf.bN.ne_zero i (Subtype.ext (by simpa [hzero] using snf.snf i))
      simp [s, smithDiagonal, snf.f.injective.extend_apply, ha]
    · intro j _ hj
      have hnot : ¬ ∃ i, snf.f i = j := by simpa using hj
      simp [s, smithDiagonal, Function.extend_apply' _ _ _ hnot]
  exact hprod.le.trans (smith_diagonal_product_le A snf hdim hA)

/-- The diagonal reduction expresses the number of solutions as a product of
scalar solution counts. -/
theorem exists_card_homogeneous_system_eq_prod {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℤ) : ∃ s : κ → ℤ, ∀ n : ℕ,
      Nat.card {x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = 0} =
        ∏ j, Nat.card {z : ZMod n // (s j : ZMod n) * z = 0} := by
  obtain ⟨s, hs⟩ := exists_diagonal_homogeneous_system A
  exact ⟨s, fun n => (Nat.card_congr (hs n).some).trans Nat.card_pi⟩

end Erdos361
