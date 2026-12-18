module

public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves1
import Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves2
import Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves3
import Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves4
import Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves5
import Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves6
import Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves7
import Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves8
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


open O2LeftFiveCertificatesCell01

theorem o2_left_five_cell_1 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 5 a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    (hsplit4 : ∀ L : ℝ, T7.SlopeUpTo P (5 / 18) L ∨ T7.DenseBelow P (5 / 18) L)
    : P (37 / 84) ≤ 3 / 28 := by
  by_cases hcut0 : 0 ≤ (-a + 37 / 399)
  · by_cases hcut1 : 0 ≤ (3 * a / 4 - w)
    · by_cases hcut2 : 0 ≤ (a + 12 * w / 17 - 12 / 85)
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (3 * a) with hLthree3 | hDthree3
              · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                · rcases hsplit (3 * a + w) with hLthree5 | hDthree5
                  · exact left_five_leaf_10 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree5
                  · exact left_five_leaf_9 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree4 hDthree5
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_8 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree3 hDthree4 hLfour0
                  · exact left_five_leaf_7 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree3 hDthree4 hDfour0
              · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                · exact left_five_leaf_6 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree2 hDthree3 hLfour0
                · exact left_five_leaf_5 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree2 hDthree3 hDfour0
            · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
              · exact left_five_leaf_4 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree1 hDthree2 hLfour0
              · exact left_five_leaf_3 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree1 hDthree2 hDfour0
          · exact left_five_leaf_2 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree0 hDthree1
        · exact left_five_leaf_1 rows hlo hhi gates hcut0 hcut1 hcut2 hDthree0
      · by_cases hcut3 : 0 ≤ (a + 12 * w / 121 - 12 / 121)
        · by_cases hcut4 : 0 ≤ (-7 * a / 15 - w + 47 / 420)
          · by_cases hcut5 : 0 ≤ (a + 30 * w / 43 - 6 / 43)
            · rcases hsplit (2 * a) with hLthree0 | hDthree0
              · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                  · rcases hsplit (3 * a) with hLthree3 | hDthree3
                    · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                      · rcases hsplit (3 * a + w) with hLthree5 | hDthree5
                        · exact left_five_leaf_19 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree5
                        · exact left_five_leaf_18 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree4 hDthree5
                      · exact left_five_leaf_17 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree3 hDthree4
                    · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                      · exact left_five_leaf_16 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree2 hDthree3 hLfour0
                      · exact left_five_leaf_15 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree2 hDthree3 hDfour0
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_14 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree1 hDthree2 hLfour0
                    · exact left_five_leaf_13 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree1 hDthree2 hDfour0
                · exact left_five_leaf_12 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree0 hDthree1
              · exact left_five_leaf_11 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hDthree0
            · rcases hsplit (2 * a) with hLthree0 | hDthree0
              · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                  · rcases hsplit (3 * a) with hLthree3 | hDthree3
                    · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                      · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                        · exact left_five_leaf_28 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree4 hLfour0
                        · exact left_five_leaf_27 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree4 hDfour0
                      · exact left_five_leaf_26 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree3 hDthree4
                    · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                      · exact left_five_leaf_25 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree2 hDthree3 hLfour0
                      · exact left_five_leaf_24 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree2 hDthree3 hDfour0
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_23 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree1 hDthree2 hLfour0
                    · exact left_five_leaf_22 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree1 hDthree2 hDfour0
                · exact left_five_leaf_21 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree0 hDthree1
              · exact left_five_leaf_20 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hDthree0
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
              · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                · rcases hsplit (3 * a) with hLthree3 | hDthree3
                  · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                    · rcases hsplit (3 * a + w) with hLthree5 | hDthree5
                      · exact left_five_leaf_37 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree5
                      · exact left_five_leaf_36 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree4 hDthree5
                    · exact left_five_leaf_35 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree3 hDthree4
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_34 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree2 hDthree3 hLfour0
                    · exact left_five_leaf_33 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree2 hDthree3 hDfour0
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_32 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree1 hDthree2 hLfour0
                  · exact left_five_leaf_31 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree1 hDthree2 hDfour0
              · exact left_five_leaf_30 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree0 hDthree1
            · exact left_five_leaf_29 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hDthree0
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
            · rcases hsplit (6 / 25) with hLthree2 | hDthree2
              · rcases hsplit (3 * a) with hLthree3 | hDthree3
                · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                  · exact left_five_leaf_45 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree4
                  · exact left_five_leaf_44 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree3 hDthree4
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_43 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree2 hDthree3 hLfour0
                  · exact left_five_leaf_42 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree2 hDthree3 hDfour0
              · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                · exact left_five_leaf_41 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree1 hDthree2 hLfour0
                · exact left_five_leaf_40 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree1 hDthree2 hDfour0
            · exact left_five_leaf_39 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree0 hDthree1
          · exact left_five_leaf_38 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact left_five_leaf_53 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree4
              · exact left_five_leaf_52 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree3 hDthree4
            · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
              · exact left_five_leaf_51 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree2 hDthree3 hLfour0
              · exact left_five_leaf_50 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree2 hDthree3 hDfour0
          · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
            · exact left_five_leaf_49 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree1 hDthree2 hLfour0
            · exact left_five_leaf_48 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree1 hDthree2 hDfour0
        · exact left_five_leaf_47 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree0 hDthree1
      · exact left_five_leaf_46 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hDthree0
  · by_cases hcut1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103)
    · by_cases hcut2 : 0 ≤ (a + 36 * w / 47 - 1 / 7)
      · by_cases hcut3 : 0 ≤ (29 * a / 60 + w - 47 / 420)
        · by_cases hcut4 : 0 ≤ (a + 24 * w / 55 - 47 / 385)
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
              · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                · rcases hsplit (3 * a) with hLthree3 | hDthree3
                  · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                    · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                      · exact left_five_leaf_62 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 hcut4 hLthree4 hLfour0
                      · exact left_five_leaf_61 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 hcut4 hLthree4 hDfour0
                    · exact left_five_leaf_60 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 hcut4 hLthree3 hDthree4
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_59 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 hcut4 hLthree2 hDthree3 hLfour0
                    · exact left_five_leaf_58 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 hcut4 hLthree2 hDthree3 hDfour0
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_57 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 hcut4 hLthree1 hDthree2 hLfour0
                  · exact left_five_leaf_56 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 hcut4 hLthree1 hDthree2 hDfour0
              · exact left_five_leaf_55 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 hcut4 hLthree0 hDthree1
            · exact left_five_leaf_54 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 hcut4 hDthree0
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
              · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                · rcases hsplit (3 * a) with hLthree3 | hDthree3
                  · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                    · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                      · exact left_five_leaf_71 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree4 hLfour0
                      · exact left_five_leaf_70 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree4 hDfour0
                    · exact left_five_leaf_69 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree3 hDthree4
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_68 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree2 hDthree3 hLfour0
                    · exact left_five_leaf_67 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree2 hDthree3 hDfour0
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_66 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree1 hDthree2 hLfour0
                  · exact left_five_leaf_65 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree1 hDthree2 hDfour0
              · exact left_five_leaf_64 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree0 hDthree1
            · exact left_five_leaf_63 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hDthree0
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
            · rcases hsplit (6 / 25) with hLthree2 | hDthree2
              · rcases hsplit (3 * a) with hLthree3 | hDthree3
                · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_80 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree4 hLfour0
                    · exact left_five_leaf_79 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree4 hDfour0
                  · exact left_five_leaf_78 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree3 hDthree4
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_77 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree2 hDthree3 hLfour0
                  · exact left_five_leaf_76 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree2 hDthree3 hDfour0
              · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                · exact left_five_leaf_75 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree1 hDthree2 hLfour0
                · exact left_five_leaf_74 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree1 hDthree2 hDfour0
            · exact left_five_leaf_73 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree0 hDthree1
          · exact left_five_leaf_72 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hDthree0
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (3 * a) with hLthree3 | hDthree3
              · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                · exact left_five_leaf_88 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hLthree4
                · exact left_five_leaf_87 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hLthree3 hDthree4
              · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                · exact left_five_leaf_86 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hLthree2 hDthree3 hLfour0
                · exact left_five_leaf_85 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hLthree2 hDthree3 hDfour0
            · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
              · exact left_five_leaf_84 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hLthree1 hDthree2 hLfour0
              · exact left_five_leaf_83 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hLthree1 hDthree2 hDfour0
          · exact left_five_leaf_82 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hLthree0 hDthree1
        · exact left_five_leaf_81 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · rcases hsplit4 (2 * a) with hLfour0 | hDfour0
                · exact left_five_leaf_97 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hLthree4 hLfour0
                · exact left_five_leaf_96 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hLthree4 hDfour0
              · exact left_five_leaf_95 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hLthree3 hDthree4
            · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
              · exact left_five_leaf_94 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hLthree2 hDthree3 hLfour0
              · exact left_five_leaf_93 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hLthree2 hDthree3 hDfour0
          · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
            · exact left_five_leaf_92 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hLthree1 hDthree2 hLfour0
            · exact left_five_leaf_91 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hLthree1 hDthree2 hDfour0
        · exact left_five_leaf_90 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hLthree0 hDthree1
      · exact left_five_leaf_89 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hDthree0

end Erdos361.Row6
