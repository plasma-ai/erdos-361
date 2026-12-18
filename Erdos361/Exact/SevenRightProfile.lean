module

public import Erdos361.Exact.SevenRightData
import Erdos361.Exact.SevenRightDense
import Erdos361.Exact.SevenRightSmall
import Erdos361.Exact.SevenRightLower
import Erdos361.Exact.SevenRightUpper
import Erdos361.Exact.SevenRightLarge

/-! # The two equality cases at the beginning of the order-seven ramp -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Away from the left endpoint only the progression can attain equality. -/
theorem seven_right_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : SevenRightData U S P a s) : SevenRightShape U S P s := by
  rcases le_total (1 / 8) a with h | hu
  · exact seven_right_large D h
  rcases le_total (1 / 10) a with hl | h
  · rcases le_or_gt s (3 / 8) with hs | hs
    · exact seven_right_lower D hl hu hs
    · exact (seven_right_upper D hl hu hs).elim
  by_cases hs : Row17.SparsePrefix P s
  · exact seven_right_small D hs h
  · exact seven_right_dense D hs

end Erdos361.Reciprocal
