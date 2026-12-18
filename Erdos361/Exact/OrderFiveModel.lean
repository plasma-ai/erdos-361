module

public import Erdos361.Exact.RampShapePostExtend
public import Erdos361.Exact.RampFiveFinite
import Erdos361.Exact.RampShapeModel

/-! # Exact size of the two progressions in the order-five model -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The two progressions are disjoint when five does not divide the target.
The inverse index map for the second progression sends j to 5j - n. -/
theorem ramp_five_model_card {N n : ℕ} (h5 : ¬ 5 ∣ n) :
    (rampModelFive N n).card = rampFiveCount N n := by
  refine le_antisymm (ramp_model_card N n) ?_
  have hd : Disjoint (multiplesInInterval N 5)
      ((Finset.Ioc (n / 4) N).filter fun x => 5 ∣ x + n) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have := (Finset.mem_filter.mp hy).2
    omega
  rw [rampModelFive, rampFiveCount, Finset.card_union_of_disjoint hd,
    multiplesInInterval_card N (by decide)]
  apply Nat.add_le_add_left
  rw [← Nat.card_Ioc]
  apply Finset.card_le_card_of_injOn (fun j => 5 * j - n)
  · intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hj
    dsimp only
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi j hj h
    have := (Finset.mem_Ioc.mp hi).1
    have := (Finset.mem_Ioc.mp hj).1
    dsimp only at h
    omega

end Erdos361.Reciprocal
