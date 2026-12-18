module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Equiv

public section

namespace Erdos361

open scoped BigOperators

/-- A surjective additive homomorphism takes the uniform average on a finite
source group to the uniform average on its target. -/
theorem expect_comp_surjective_addHom {G H E : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] [AddCommMonoid E] [Module ℚ≥0 E]
    (f : G →+ H) (hf : Function.Surjective f) (w : H → E) :
    (𝔼 x, w (f x)) = 𝔼 y, w y := by
  have shift (h : H) : (𝔼 x, w (f x + h)) = 𝔼 x, w (f x) := by
    obtain ⟨a, rfl⟩ := hf h
    exact Fintype.expect_equiv (Equiv.addRight a) _ _ fun x => by simp
  have translate (x : G) : (𝔼 y, w (f x + y)) = 𝔼 y, w y :=
    Fintype.expect_equiv (Equiv.addLeft (f x)) _ _ fun _ => rfl
  calc
    _ = 𝔼 _ : H, 𝔼 x, w (f x) := (Fintype.expect_const _).symm
    _ = 𝔼 y, 𝔼 x, w (f x + y) := by simp_rw [shift]
    _ = 𝔼 x, 𝔼 y, w (f x + y) := Finset.expect_comm _ _ _
    _ = 𝔼 y, w y := by simp_rw [translate, Fintype.expect_const]

end Erdos361
