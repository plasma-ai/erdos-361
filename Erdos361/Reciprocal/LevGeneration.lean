module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

public section

open scoped Pointwise

namespace Erdos361.Reciprocal

/-- A nonempty set of residues stable under addition by a gcd-one set contains every residue. -/
theorem eq_univ_of_add_zmod_image_eq_self {B : Finset ℕ} {L : ℕ} [NeZero L]
    {S : Finset (ZMod L)} (hgcd : B.gcd id = 1) (hS : S.Nonempty)
    (hstable : S + B.image (fun x : ℕ => (x : ZMod L)) = S) : S = Finset.univ := by
  let H := AddAction.stabilizer (ZMod L) S
  have hgenerator (b : ℕ) (hb : b ∈ B) : (b : ZMod L) ∈ H := by
    apply AddAction.mem_stabilizer_finset'.mpr
    intro s hs
    rw [vadd_eq_add, add_comm, ← hstable]
    exact Finset.add_mem_add hs (Finset.mem_image_of_mem _ hb)
  have hcastGcd (T : Finset ℕ) :
      T.gcd (fun b : ℕ => (b : ℤ)) = ((T.gcd id : ℕ) : ℤ) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T hb ih =>
      rw [Finset.gcd_insert, Finset.gcd_insert, ih, ← Int.coe_gcd]
      rfl
  let cast := Int.castAddHom (ZMod L)
  let Bℤ := B.image (fun b : ℕ => (b : ℤ))
  have hclosure : AddSubgroup.closure (Bℤ : Set ℤ) = ⊤ := by
    rw [Int.closure_eq_zmultiples_finsetGcd, Finset.gcd_image]
    change AddSubgroup.zmultiples (B.gcd (fun b : ℕ => (b : ℤ))) = ⊤
    rw [hcastGcd B, hgcd, Int.natCast_one, Int.zmultiples_one]
  have htop : (⊤ : AddSubgroup ℤ) ≤ H.comap cast := by
    rw [← hclosure]
    apply (AddSubgroup.closure_le (H.comap cast)).mpr
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact AddSubgroup.mem_comap.mpr (by simpa [cast] using hgenerator b hb)
  have hall (a : ZMod L) : a ∈ H := by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    exact AddSubgroup.mem_comap.mp (htop (AddSubgroup.mem_top z))
  obtain ⟨s, hs⟩ := hS
  apply Finset.eq_univ_of_forall
  intro a
  have hmem := AddAction.mem_stabilizer_finset'.mp (hall (a - s)) hs
  simpa only [vadd_eq_add, sub_add_cancel] using hmem

end Erdos361.Reciprocal
