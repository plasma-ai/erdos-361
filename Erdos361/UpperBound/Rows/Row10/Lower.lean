module

public import Erdos361.UpperBound.Rows.T1.Assembly
import Erdos361.UpperBound.Rows.Row10.Growth
import Erdos361.UpperBound.Rows.Row10.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The row 10 lower cutoff range through `9/22` -/

@[expose] public section

namespace Erdos361

/-- The growth and short-prefix proofs cover every cutoff from `1/3` through `9/22`. -/
theorem row10_lower_scaled {c : ℝ} (hlo : 1 / 3 ≤ c) (hhi : c ≤ 9 / 22) :
    ScaledPrefixBound 6 c (2 / 5 * c - 1 / 20) 0 c := by
  rcases le_or_gt c (3 / 8) with hc | hc
  · exact row10_growth_scaled hlo hc
  · exact Row10.row10_short_scaled (by linarith) hhi

/-- The closed restriction of row 10 through the short-prefix endpoint. -/
theorem row10_lower_holds : (⟨6, 1 / 3, 9 / 22, 2 / 5, -1 / 20⟩ : MiddleRow).Holds := by
  apply T1.middleRow_of_scaled (by norm_num) (by norm_num)
  · intro c hc _
    norm_num at hc ⊢
    linarith
  · intro c hc ht
    norm_num at hc ht ⊢
    simpa only [sub_eq_add_neg] using row10_lower_scaled hc ht

end Erdos361
