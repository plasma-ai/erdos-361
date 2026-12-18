module

public import Erdos361.Certificates.Row17DenseNormalize.Data
import Mathlib.Tactic.NormNum

/-! # Target relabeling by a unit -/

@[expose] public section

namespace Erdos361.Certificates.Row17DenseNormalize

/-- Every target in the conductor-order range can be relabeled by a unit to its
greatest common divisor with the order. -/
theorem exists_unit {d : ℕ} (hd₀ : 7 ≤ d) (hd₁ : d ≤ 20) (b : ZMod d) (hb₀ : b ≠ 0) :
    ∃ u : (ZMod d)ˣ, (u : ZMod d) * b = (d.gcd b.val : ℕ) := by
  have : NeZero d := ⟨by omega⟩
  have hd : d ∈ List.range' 7 14 := List.mem_range'.mpr ⟨d - 7, by omega, by omega⟩
  have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb₀ ((ZMod.val_eq_zero b).mp h)
  have hbtop := ZMod.val_lt b
  have hb : b.val ∈ List.range' 1 (d - 1) := List.mem_range'.mpr
    ⟨b.val - 1, by omega, by omega⟩
  obtain ⟨u, _, hu⟩ := List.any_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp data_ok d hd) b.val hb)
  obtain ⟨hunit, htarget⟩ := Bool.and_eq_true_iff.mp hu
  have hcop : u.Coprime d := Nat.beq_eq.mp hunit
  refine ⟨ZMod.unitOfCoprime u hcop, ?_⟩
  calc (↑(ZMod.unitOfCoprime u hcop) : ZMod d) * b = ((u * b.val : ℕ) : ZMod d) := by
          rw [ZMod.coe_unitOfCoprime, Nat.cast_mul, ZMod.natCast_zmod_val]
    _ = (d.gcd b.val : ℕ) := by rw [← ZMod.natCast_mod (u * b.val) d, Nat.beq_eq.mp htarget]

end Erdos361.Certificates.Row17DenseNormalize
