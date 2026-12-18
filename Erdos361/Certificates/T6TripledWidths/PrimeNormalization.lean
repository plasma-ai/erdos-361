module

public import Erdos361.Certificates.T6TripledWidths.CoreCoverage
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # Normalize the nonzero target in a prime quotient -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T6TripledWidths

/-- For a checked prime order, multiplication by the inverse of a nonzero target takes
every omitted-target core to the checked list at target one. -/
theorem coverPrimeOfNonzeroTarget {p k : ℕ} [Fact p.Prime] (hcheck : levelCovered p 1 k = true)
    {b : ZMod p} (hb : b ≠ 0) {C : Finset (ZMod p)} (hcard : C.card = k + 1)
    (hzero : 0 ∈ C) (hmiss : b ∉ (C + C) + C) :
    ∃ l : List ℕ, l.toFinset = C.image (fun x => (b⁻¹ * x).val) ∧ ⟨p, 1, l⟩ ∈ knownKeys := by
  let f (x : ZMod p) := b⁻¹ * x
  let D := C.image f
  have hunit : b⁻¹ ≠ 0 := inv_ne_zero hb
  have hinj : Function.Injective f := fun _ _ h => mul_left_cancel₀ hunit h
  have hcard' : D.card = k + 1 := (Finset.card_image_of_injective _ hinj).trans hcard
  have hzero' : 0 ∈ D := Finset.mem_image.mpr ⟨0, hzero, mul_zero _⟩
  have hmiss' : (1 : ZMod p) ∉ (D + D) + D := by
    intro h
    obtain ⟨s, hs, z', hz', hsum⟩ := Finset.mem_add.mp h
    obtain ⟨x', hx', y', hy', hxy⟩ := Finset.mem_add.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    have hxyz : x + y + z = b := hinj (by
      simp only [f, mul_add, inv_mul_cancel₀ hb]
      rwa [hxy])
    exact hmiss (Finset.mem_add.mpr ⟨x + y, Finset.mem_add.mpr ⟨x, hx, y, hy, rfl⟩, z, hz, hxyz⟩)
  obtain ⟨l, hl, hkey⟩ := coverZMod hcheck hcard' hzero' (by simpa only [Nat.cast_one] using hmiss')
  refine ⟨l, ?_, hkey⟩
  simpa only [D, f, Finset.image_image, Function.comp_def] using hl

end Erdos361.Certificates.T6TripledWidths
