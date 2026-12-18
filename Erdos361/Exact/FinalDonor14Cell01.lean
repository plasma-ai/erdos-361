module

public import Erdos361.UpperBound.Rows.Row6.O2MiddleRows
import Erdos361.Exact.FinalDonor14Cell01Leaves1
import Erdos361.Exact.FinalDonor14Cell01Leaves2
import Erdos361.Exact.FinalDonor14Cell01Leaves3
import Erdos361.Exact.FinalDonor14Cell01Leaves4
import Erdos361.Exact.FinalDonor14Cell01Leaves5
import Erdos361.Exact.FinalDonor14Cell01Leaves6
import Erdos361.UpperBound.Rows.Row6.O2UpperRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict O2 word certificates for the parameter-four donor -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

open Erdos361.Reciprocal.O2MiddleCertificatesCell01

theorem o2_middle_cell_1 (rows : O2MiddleRows P a p w)
    (gates : O2MiddleGates a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) < 3 / 28 := by
  by_cases hcut0 : 0 ≤ (-41 * a / 48 - w + 47 / 336)
  · by_cases hcut1 : 0 ≤ (a + 2 * w / 3 - 19 / 150)
    · by_cases hcut2 : 0 ≤ (a + 24 * w / 41 - 37 / 287)
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (3 * a) with hLthree3 | hDthree3
              · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                · exact middle_leaf_6 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree4
                · exact middle_leaf_5 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree3 hDthree4
              · exact middle_leaf_4 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree2 hDthree3
            · exact middle_leaf_3 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree1 hDthree2
          · exact middle_leaf_2 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree0 hDthree1
        · exact middle_leaf_1 rows hlo hhi gates hcut0 hcut1 hcut2 hDthree0
      · by_cases hcut3 : 0 ≤ (a + 48 * w / 97 - 12 / 97)
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
            · rcases hsplit (6 / 25) with hLthree2 | hDthree2
              · rcases hsplit (3 * a) with hLthree3 | hDthree3
                · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                  · exact middle_leaf_12 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) hcut3 hLthree4
                  · exact middle_leaf_11 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) hcut3 hLthree3 hDthree4
                · exact middle_leaf_10 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hcut3 hLthree2 hDthree3
              · exact middle_leaf_9 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                  hcut3 hLthree1 hDthree2
            · exact middle_leaf_8 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                hcut3 hLthree0 hDthree1
          · exact middle_leaf_7 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3
              hDthree0
        · by_cases hcut4 : 0 ≤ (a + 4 * w / 7 - 37 / 294)
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
              · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                · rcases hsplit (3 * a) with hLthree3 | hDthree3
                  · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                    · exact middle_leaf_18 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hcut4 hLthree4
                    · exact middle_leaf_17 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hcut4 hLthree3 hDthree4
                  · exact middle_leaf_16 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hcut4 hLthree2 hDthree3
                · exact middle_leaf_15 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hcut4 hLthree1 hDthree2
              · exact middle_leaf_14 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                  (le_of_lt (lt_of_not_ge hcut3)) hcut4 hLthree0 hDthree1
            · exact middle_leaf_13 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                (le_of_lt (lt_of_not_ge hcut3)) hcut4 hDthree0
          · by_cases hcut5 : 0 ≤ (-13 * a / 24 + w)
            · by_cases hcut6 : 0 ≤ (a + 18 * w / 53 - 6 / 53)
              · rcases hsplit (2 * a) with hLthree0 | hDthree0
                · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                  · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                    · rcases hsplit (3 * a) with hLthree3 | hDthree3
                      · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                        · exact middle_leaf_24 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt
                            (lt_of_not_ge hcut4)) hcut5 hcut6 hLthree4
                        · exact middle_leaf_23 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt
                            (lt_of_not_ge hcut4)) hcut5 hcut6 hLthree3 hDthree4
                      · exact middle_leaf_22 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                          hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4))
                          hcut5 hcut6 hLthree2 hDthree3
                    · exact middle_leaf_21 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4))
                        hcut5 hcut6 hLthree1 hDthree2
                  · exact middle_leaf_20 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hcut5
                      hcut6 hLthree0 hDthree1
                · exact middle_leaf_19 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hcut5
                    hcut6 hDthree0
              · rcases hsplit (2 * a) with hLthree0 | hDthree0
                · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                  · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                    · rcases hsplit (3 * a) with hLthree3 | hDthree3
                      · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                        · exact middle_leaf_30 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt
                            (lt_of_not_ge hcut4)) hcut5 (le_of_lt (lt_of_not_ge hcut6)) hLthree4
                        · exact middle_leaf_29 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt
                            (lt_of_not_ge hcut4)) hcut5 (le_of_lt (lt_of_not_ge hcut6)) hLthree3
                            hDthree4
                      · exact middle_leaf_28 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                          hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4))
                          hcut5 (le_of_lt (lt_of_not_ge hcut6)) hLthree2 hDthree3
                    · exact middle_leaf_27 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4))
                        hcut5 (le_of_lt (lt_of_not_ge hcut6)) hLthree1 hDthree2
                  · exact middle_leaf_26 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hcut5
                      (le_of_lt (lt_of_not_ge hcut6)) hLthree0 hDthree1
                · exact middle_leaf_25 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hcut5
                    (le_of_lt (lt_of_not_ge hcut6)) hDthree0
            · by_cases hcut6 : 0 ≤ (a + 24 * w / 43 - 37 / 301)
              · rcases hsplit (2 * a) with hLthree0 | hDthree0
                · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                  · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                    · rcases hsplit (3 * a) with hLthree3 | hDthree3
                      · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                        · exact middle_leaf_36 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt
                            (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hLthree4
                        · exact middle_leaf_35 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt
                            (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hLthree3
                            hDthree4
                      · exact middle_leaf_34 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                          hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4))
                          (le_of_lt (lt_of_not_ge hcut5)) hcut6 hLthree2 hDthree3
                    · exact middle_leaf_33 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4))
                        (le_of_lt (lt_of_not_ge hcut5)) hcut6 hLthree1 hDthree2
                  · exact middle_leaf_32 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4))
                      (le_of_lt (lt_of_not_ge hcut5)) hcut6 hLthree0 hDthree1
                · exact middle_leaf_31 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4))
                    (le_of_lt (lt_of_not_ge hcut5)) hcut6 hDthree0
              · rcases hsplit (2 * a) with hLthree0 | hDthree0
                · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                  · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                    · rcases hsplit (3 * a) with hLthree3 | hDthree3
                      · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                        · exact middle_leaf_42 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt
                            (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) (le_of_lt
                            (lt_of_not_ge hcut6)) hLthree4
                        · exact middle_leaf_41 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt
                            (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) (le_of_lt
                            (lt_of_not_ge hcut6)) hLthree3 hDthree4
                      · exact middle_leaf_40 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                          hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4))
                          (le_of_lt (lt_of_not_ge hcut5)) (le_of_lt (lt_of_not_ge hcut6)) hLthree2
                          hDthree3
                    · exact middle_leaf_39 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4))
                        (le_of_lt (lt_of_not_ge hcut5)) (le_of_lt (lt_of_not_ge hcut6)) hLthree1
                        hDthree2
                  · exact middle_leaf_38 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4))
                      (le_of_lt (lt_of_not_ge hcut5)) (le_of_lt (lt_of_not_ge hcut6)) hLthree0
                      hDthree1
                · exact middle_leaf_37 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) (le_of_lt (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4))
                    (le_of_lt (lt_of_not_ge hcut5)) (le_of_lt (lt_of_not_ge hcut6)) hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact middle_leaf_48 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree4
              · exact middle_leaf_47 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree3 hDthree4
            · exact middle_leaf_46 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree2
                hDthree3
          · exact middle_leaf_45 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree1
              hDthree2
        · exact middle_leaf_44 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree0
            hDthree1
      · exact middle_leaf_43 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hDthree0
  · rcases hsplit (2 * a) with hLthree0 | hDthree0
    · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
      · rcases hsplit (6 / 25) with hLthree2 | hDthree2
        · rcases hsplit (3 * a) with hLthree3 | hDthree3
          · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
            · exact middle_leaf_54 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree4
            · exact middle_leaf_53 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree3
                hDthree4
          · exact middle_leaf_52 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree2
              hDthree3
        · exact middle_leaf_51 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree1 hDthree2
      · exact middle_leaf_50 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree0 hDthree1
    · exact middle_leaf_49 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hDthree0

end Erdos361.Reciprocal
