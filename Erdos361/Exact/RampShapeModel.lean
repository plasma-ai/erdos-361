module

public import Erdos361.Reciprocal.Lower

/-! # Counting the two progressions in the order-five model -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Each site of the second progression gives an index strictly
above n / 4 by translation by n and division by five. -/
theorem ramp_model_card (N n : ℕ) :
    (multiplesInInterval N 5 ∪ ((Finset.Ioc (n / 4) N).filter fun x => 5 ∣ x + n)).card ≤
      N / 5 + ((N + n) / 5 - n / 4) := by
  apply (Finset.card_union_le _ _).trans
  rw [multiplesInInterval_card _ (by decide : 0 < 5)]
  apply Nat.add_le_add_left
  rw [← Nat.card_Ioc]
  apply Finset.card_le_card_of_injOn (fun x => (x + n) / 5)
  · intro x hx
    obtain ⟨h, hdiv⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp h
    apply Finset.mem_Ioc.mpr
    dsimp only
    constructor <;> omega
  · intro x hx y hy h
    have h₁ := (Finset.mem_filter.mp hx).2
    have h₂ := (Finset.mem_filter.mp hy).2
    dsimp only at h
    omega

end Erdos361.Reciprocal
