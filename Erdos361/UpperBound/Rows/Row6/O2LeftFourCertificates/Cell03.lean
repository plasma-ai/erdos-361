module

public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell03.Leaves1
import Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell03.Leaves2
import Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell03.Leaves3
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


open O2LeftFourCertificatesCell03

theorem o2_left_four_cell_3 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 4 a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) ≤ 3 / 28 := by
  by_cases hcut0 : 0 ≤ (-29 * a / 60 - w + 47 / 420)
  · by_cases hcut1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43)
    · by_cases hcut2 : 0 ≤ (-a / 2 - w + 47 / 420)
      · by_cases hcut3 : 0 ≤ (a + 20 * w / 29 - 4 / 29)
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
            · rcases hsplit (6 / 25) with hLthree2 | hDthree2
              · rcases hsplit (3 * a) with hLthree3 | hDthree3
                · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                  · exact left_four_leaf_6 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree4
                  · exact left_four_leaf_5 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree3 hDthree4
                · exact left_four_leaf_4 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree2 hDthree3
              · exact left_four_leaf_3 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree1 hDthree2
            · exact left_four_leaf_2 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree0 hDthree1
          · exact left_four_leaf_1 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hDthree0
        · by_cases hcut4 : 0 ≤ (a + 5 * w / 6 - 37 / 252)
          · by_cases hcut5 : 0 ≤ (13 * a / 16 + w - 47 / 336)
            · rcases hsplit (2 * a) with hLthree0 | hDthree0
              · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                  · rcases hsplit (3 * a) with hLthree3 | hDthree3
                    · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                      · exact left_four_leaf_12 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hcut4 hcut5 hLthree4
                      · exact left_four_leaf_11 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hcut4 hcut5 hLthree3 hDthree4
                    · exact left_four_leaf_10 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hcut4 hcut5 hLthree2 hDthree3
                  · exact left_four_leaf_9 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hcut4 hcut5 hLthree1 hDthree2
                · exact left_four_leaf_8 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hcut4 hcut5 hLthree0 hDthree1
              · exact left_four_leaf_7 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hcut4 hcut5 hDthree0
            · rcases hsplit (2 * a) with hLthree0 | hDthree0
              · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                  · rcases hsplit (3 * a) with hLthree3 | hDthree3
                    · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                      · exact left_four_leaf_18 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree4
                      · exact left_four_leaf_17 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree3 hDthree4
                    · exact left_four_leaf_16 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree2 hDthree3
                  · exact left_four_leaf_15 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree1 hDthree2
                · exact left_four_leaf_14 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree0 hDthree1
              · exact left_four_leaf_13 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hcut4 (le_of_lt (lt_of_not_ge hcut5)) hDthree0
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
              · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                · rcases hsplit (3 * a) with hLthree3 | hDthree3
                  · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                    · exact left_four_leaf_24 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree4
                    · exact left_four_leaf_23 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree3 hDthree4
                  · exact left_four_leaf_22 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree2 hDthree3
                · exact left_four_leaf_21 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree1 hDthree2
              · exact left_four_leaf_20 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree0 hDthree1
            · exact left_four_leaf_19 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hDthree0
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (3 * a) with hLthree3 | hDthree3
              · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                · exact left_four_leaf_30 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hLthree4
                · exact left_four_leaf_29 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hLthree3 hDthree4
              · exact left_four_leaf_28 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hLthree2 hDthree3
            · exact left_four_leaf_27 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hLthree1 hDthree2
          · exact left_four_leaf_26 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hLthree0 hDthree1
        · exact left_four_leaf_25 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact left_four_leaf_36 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree4
              · exact left_four_leaf_35 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree3 hDthree4
            · exact left_four_leaf_34 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree2 hDthree3
          · exact left_four_leaf_33 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree1 hDthree2
        · exact left_four_leaf_32 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree0 hDthree1
      · exact left_four_leaf_31 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hDthree0
  · rcases hsplit (2 * a) with hLthree0 | hDthree0
    · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
      · rcases hsplit (6 / 25) with hLthree2 | hDthree2
        · rcases hsplit (3 * a) with hLthree3 | hDthree3
          · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
            · exact left_four_leaf_42 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree4
            · exact left_four_leaf_41 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree3 hDthree4
          · exact left_four_leaf_40 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree2 hDthree3
        · exact left_four_leaf_39 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree1 hDthree2
      · exact left_four_leaf_38 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree0 hDthree1
    · exact left_four_leaf_37 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hDthree0

end Erdos361.Row6
