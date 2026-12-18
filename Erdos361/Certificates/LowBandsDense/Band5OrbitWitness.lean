module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Mathlib.Algebra.GroupWithZero.Action.Basic
import Mathlib.Data.ZMod.Units

/-! # Target-fixing units for marked Band 5 checks -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5FastEnumeration

/-- A modular multiplier sends a physical mark to a representative with a checked root. -/
theorem certifiedOrbit_of_witnesses {d b : ℕ} [NeZero d] (hb : b < d) (reps : List ℕ)
    (hw : ∀ j < d, ∃ u : ℕ, u.Coprime d ∧ u * b % d = b ∧ u * j % d ∈ reps)
    (hroots : ∀ r ∈ reps, checkPrefix d b r [] = true) (j : ZMod d) :
    ∃ τ : ZMod d ≃+ ZMod d, τ (b : ZMod d) = b ∧ checkPrefix d b (τ j).val [] = true := by
  obtain ⟨u, hu, hfix, hrep⟩ := hw j.val (ZMod.val_lt j)
  let τ := DistribMulAction.toAddEquiv (ZMod d) (ZMod.unitOfCoprime u hu)
  have hmul (y : ZMod d) : τ y = (u : ZMod d) * y := rfl
  have hval (y : ZMod d) : (τ y).val = u * y.val % d := by
    calc
      (τ y).val = ((u : ZMod d) * (y.val : ZMod d)).val := by
        simp only [ZMod.natCast_zmod_val, hmul]
      _ = u * y.val % d := by rw [← Nat.cast_mul, ZMod.val_natCast]
  refine ⟨τ, ?_, ?_⟩
  · apply ZMod.val_injective d
    rw [hval, ZMod.val_natCast_of_lt hb, hfix]
  · rw [hval]
    exact hroots _ hrep

end Erdos361.Certificates.LowBandsDense.Band5FastEnumeration
