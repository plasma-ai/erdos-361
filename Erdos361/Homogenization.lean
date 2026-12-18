module

public import Erdos361.FiberCard
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Erdos361

variable {ι κ : Type*} [Fintype κ]

/-- Homogenize the equations by giving their right side a scalar coordinate. -/
def augmentAffine (A : Matrix ι κ ℤ) (w : ι → ℤ) : Matrix ι (Option κ) ℤ :=
  fun i => Option.elim' (-w i) (A i)

private theorem card_equations (n : ℕ) (A : Matrix ι κ ℤ) (w : ι → ZMod n) :
    Nat.card {x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = w i} =
      Nat.card {x : κ → ZMod n // (A.map (Int.cast : ℤ → ZMod n)).mulVecLin x = w} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => funext_iff.symm)

private theorem card_augmented (n : ℕ) (A : Matrix ι κ ℤ) (w : ι → ℤ) :
    Nat.card {x : Option κ → ZMod n // ∀ i, ∑ j, (augmentAffine A w i j : ZMod n) * x j = 0} =
      Nat.card {p : (κ → ZMod n) × ZMod n //
        (A.map (Int.cast : ℤ → ZMod n)).mulVecLin p.1 = p.2 • (fun i => (w i : ZMod n))} := by
  let e : (Option κ → ZMod n) ≃ (κ → ZMod n) × ZMod n :=
    Equiv.piOptionEquivProd.trans (Equiv.prodComm _ _)
  apply Nat.card_congr
  apply e.subtypeEquiv
  intro x
  change (∀ i, ∑ j, (augmentAffine A w i j : ZMod n) * x j = 0) ↔
    (A.map (Int.cast : ℤ → ZMod n)).mulVec (fun j => x (some j)) =
      x none • (fun i => (w i : ZMod n))
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [Fintype.sum_option]
  change (((-w i : ℤ) : ZMod n) * x none + ∑ j, (A i j : ZMod n) * x (some j) = 0) ↔
    (∑ j, (A i j : ZMod n) * x (some j)) = x none * (w i : ZMod n)
  rw [Int.cast_neg, neg_mul, neg_add_eq_zero, mul_comm, eq_comm]

/-- Homogenization counts affine solutions using only the cardinalities of two
homogeneous systems. The extra coordinate is the common scalar of the right side. -/
theorem card_affine_of_homogenized (n : ℕ) [NeZero n] (A : Matrix ι κ ℤ) (w : ι → ℤ) :
    Nat.card {x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = w i} =
      if Nat.card {x : Option κ → ZMod n //
          ∀ i, ∑ j, (augmentAffine A w i j : ZMod n) * x j = 0} =
        n * Nat.card {x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = 0}
      then Nat.card {x : κ → ZMod n // ∀ i, ∑ j, (A i j : ZMod n) * x j = 0}
      else 0 := by
  rw [card_augmented, card_equations n A (fun i => (w i : ZMod n)),
    card_equations n A (fun _ => (0 : ZMod n))]
  exact card_affine_fiber_via_homogenization _ _

end Erdos361
