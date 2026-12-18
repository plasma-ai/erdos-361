module

public import Erdos361.UpperBound.Rows.T1.Assembly
import Erdos361.UpperBound.Rows.Row10.Lower
import Erdos361.UpperBound.Rows.Row10.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 10 of the middle upper-bound table -/

@[expose] public section

namespace Erdos361

/-- On multiples of six the order-five ramp bounds the middle threshold from `1/3` to `17/36`. -/
theorem row10_holds : (⟨6, 1 / 3, 17 / 36, 2 / 5, -1 / 20⟩ : MiddleRow).Holds := by
  apply T1.middleRow_of_scaled (by norm_num) (by norm_num)
  · intro c hc _
    norm_num at hc ⊢
    linarith
  · intro c hc ht
    norm_num at hc ht ⊢
    rw [← sub_eq_add_neg]
    rcases le_or_gt c (9 / 22) with h | h
    · exact row10_lower_scaled hc h
    · exact row10_upper_scaled h.le ht

end Erdos361
