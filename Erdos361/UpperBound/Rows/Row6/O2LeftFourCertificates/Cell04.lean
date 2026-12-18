module

public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell04.Leaves1
import Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell04.Leaves2
import Erdos361.UpperBound.Rows.Row6.O2UpperRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # O2 word certificates -/

@[expose] public section

namespace Erdos361.Row6

open Shared

variable {P : ℝ → ℝ} {a p w : ℝ}


open O2LeftFourCertificatesCell04

theorem o2_left_four_cell_4 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 4 a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) ≤ 3 / 28 := by
  by_cases hcut0 : 0 ≤ (-a / 2 - w + 47 / 420)
  · by_cases hcut1 : 0 ≤ (a + 20 * w / 29 - 4 / 29)
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact left_four_leaf_6 rows hlo hhi gates hcut0 hcut1 hLthree4
              · exact left_four_leaf_5 rows hlo hhi gates hcut0 hcut1 hLthree3 hDthree4
            · exact left_four_leaf_4 rows hlo hhi gates hcut0 hcut1 hLthree2 hDthree3
          · exact left_four_leaf_3 rows hlo hhi gates hcut0 hcut1 hLthree1 hDthree2
        · exact left_four_leaf_2 rows hlo hhi gates hcut0 hcut1 hLthree0 hDthree1
      · exact left_four_leaf_1 rows hlo hhi gates hcut0 hcut1 hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact left_four_leaf_12 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree4
              · exact left_four_leaf_11 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree3 hDthree4
            · exact left_four_leaf_10 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree2 hDthree3
          · exact left_four_leaf_9 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree1 hDthree2
        · exact left_four_leaf_8 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree0 hDthree1
      · exact left_four_leaf_7 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hDthree0
  · rcases hsplit (2 * a) with hLthree0 | hDthree0
    · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
      · rcases hsplit (6 / 25) with hLthree2 | hDthree2
        · rcases hsplit (3 * a) with hLthree3 | hDthree3
          · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
            · exact left_four_leaf_18 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree4
            · exact left_four_leaf_17 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree3 hDthree4
          · exact left_four_leaf_16 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree2 hDthree3
        · exact left_four_leaf_15 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree1 hDthree2
      · exact left_four_leaf_14 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree0 hDthree1
    · exact left_four_leaf_13 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hDthree0

end Erdos361.Row6
