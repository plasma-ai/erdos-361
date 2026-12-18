module

public import Erdos361.UpperBound.Rows.Row6.O2MiddleRows
import Erdos361.Exact.FinalDonor14Cell02Leaves1
import Erdos361.Exact.FinalDonor14Cell02Leaves2
import Erdos361.Exact.FinalDonor14Cell02Leaves3
import Erdos361.Exact.FinalDonor14Cell02Leaves4
import Erdos361.Exact.FinalDonor14Cell02Leaves5
import Erdos361.Exact.FinalDonor14Cell02Leaves6
import Erdos361.Exact.FinalDonor14Cell02Leaves7
import Erdos361.Exact.FinalDonor14Cell02Leaves8
import Erdos361.Exact.FinalDonor14Cell02Leaves9
import Erdos361.Exact.FinalDonor14Cell02Leaves10
import Erdos361.Exact.FinalDonor14Cell02Leaves11
import Erdos361.Exact.FinalDonor14Cell02Leaves12
import Erdos361.Exact.FinalDonor14Cell02Leaves13
import Erdos361.Exact.FinalDonor14Cell02Leaves14
import Erdos361.Exact.FinalDonor14Cell02Leaves15
import Erdos361.Exact.FinalDonor14Cell02Leaves16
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

open Erdos361.Reciprocal.O2MiddleCertificatesCell02

theorem o2_middle_cell_2 (rows : O2MiddleRows P a p w)
    (gates : O2MiddleGates a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) < 3 / 28 := by
  by_cases hcut0 : 0 ≤ (a - 37 / 385)
  · by_cases hcut1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31)
    · by_cases hcut2 : 0 ≤ (-a / 2 + w)
      · by_cases hcut3 : 0 ≤ (a - 27 / 280)
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
            · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
              · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                · rcases hsplit (3 * a) with hLthree4 | hDthree4
                  · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                    · exact middle_leaf_7 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree5
                    · exact middle_leaf_6 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree4
                        hDthree5
                  · exact middle_leaf_5 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree3 hDthree4
                · exact middle_leaf_4 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree2 hDthree3
              · exact middle_leaf_3 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree1 hDthree2
            · exact middle_leaf_2 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree0 hDthree1
          · exact middle_leaf_1 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hDthree0
        · by_cases hcut4 : 0 ≤ (a + 3 * w / 14 - 3 / 28)
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
              · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                  · rcases hsplit (3 * a) with hLthree4 | hDthree4
                    · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                      · exact middle_leaf_14 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                          (lt_of_not_ge hcut3)) hcut4 hLthree5
                      · exact middle_leaf_13 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                          (lt_of_not_ge hcut3)) hcut4 hLthree4 hDthree5
                    · exact middle_leaf_12 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                        (lt_of_not_ge hcut3)) hcut4 hLthree3 hDthree4
                  · exact middle_leaf_11 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                      (lt_of_not_ge hcut3)) hcut4 hLthree2 hDthree3
                · exact middle_leaf_10 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
                    hcut3)) hcut4 hLthree1 hDthree2
              · exact middle_leaf_9 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
                  hcut3)) hcut4 hLthree0 hDthree1
            · exact middle_leaf_8 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
                hcut3)) hcut4 hDthree0
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
              · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                  · rcases hsplit (3 * a) with hLthree4 | hDthree4
                    · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                      · exact middle_leaf_21 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                          (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree5
                      · exact middle_leaf_20 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                          (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree4 hDthree5
                    · exact middle_leaf_19 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                        (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree3 hDthree4
                  · exact middle_leaf_18 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                      (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree2 hDthree3
                · exact middle_leaf_17 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
                    hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree1 hDthree2
              · exact middle_leaf_16 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
                  hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree0 hDthree1
            · exact middle_leaf_15 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
                hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hDthree0
      · by_cases hcut3 : 0 ≤ (2 * a / 3 + w - 47 / 420)
        · by_cases hcut4 : 0 ≤ (a + 24 * w / 43 - 37 / 301)
          · by_cases hcut5 : 0 ≤ (a - 27 / 280)
            · by_cases hcut6 : 0 ≤ (a + 20 * w / 29 - 79 / 609)
              · rcases hsplit (2 * a) with hLthree0 | hDthree0
                · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
                  · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                    · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                      · rcases hsplit (3 * a) with hLthree4 | hDthree4
                        · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                          · exact middle_leaf_28 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                              (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hcut6 hLthree5
                          · exact middle_leaf_27 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                              (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hcut6 hLthree4 hDthree5
                        · exact middle_leaf_26 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hcut6 hLthree3 hDthree4
                      · exact middle_leaf_25 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                          hcut2)) hcut3 hcut4 hcut5 hcut6 hLthree2 hDthree3
                    · exact middle_leaf_24 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) hcut3 hcut4 hcut5 hcut6 hLthree1 hDthree2
                  · exact middle_leaf_23 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) hcut3 hcut4 hcut5 hcut6 hLthree0 hDthree1
                · exact middle_leaf_22 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hcut3 hcut4 hcut5 hcut6 hDthree0
              · rcases hsplit (2 * a) with hLthree0 | hDthree0
                · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
                  · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                    · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                      · rcases hsplit (3 * a) with hLthree4 | hDthree4
                        · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                          · exact middle_leaf_35 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                              (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 (le_of_lt (lt_of_not_ge
                              hcut6)) hLthree5
                          · exact middle_leaf_34 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                              (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 (le_of_lt (lt_of_not_ge
                              hcut6)) hLthree4 hDthree5
                        · exact middle_leaf_33 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 (le_of_lt (lt_of_not_ge hcut6))
                            hLthree3 hDthree4
                      · exact middle_leaf_32 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                          hcut2)) hcut3 hcut4 hcut5 (le_of_lt (lt_of_not_ge hcut6)) hLthree2
                          hDthree3
                    · exact middle_leaf_31 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) hcut3 hcut4 hcut5 (le_of_lt (lt_of_not_ge hcut6)) hLthree1 hDthree2
                  · exact middle_leaf_30 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) hcut3 hcut4 hcut5 (le_of_lt (lt_of_not_ge hcut6)) hLthree0 hDthree1
                · exact middle_leaf_29 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hcut3 hcut4 hcut5 (le_of_lt (lt_of_not_ge hcut6)) hDthree0
            · rcases hsplit (2 * a) with hLthree0 | hDthree0
              · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
                · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                  · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                    · rcases hsplit (3 * a) with hLthree4 | hDthree4
                      · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                        · exact middle_leaf_42 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5))
                            hLthree5
                        · exact middle_leaf_41 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5))
                            hLthree4 hDthree5
                      · exact middle_leaf_40 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                          hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree3 hDthree4
                    · exact middle_leaf_39 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree2 hDthree3
                  · exact middle_leaf_38 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree1 hDthree2
                · exact middle_leaf_37 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree0 hDthree1
              · exact middle_leaf_36 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                  hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hDthree0
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
              · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                  · rcases hsplit (3 * a) with hLthree4 | hDthree4
                    · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                      · exact middle_leaf_49 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                          hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree5
                      · exact middle_leaf_48 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                          hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree4 hDthree5
                    · exact middle_leaf_47 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree3 hDthree4
                  · exact middle_leaf_46 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree2 hDthree3
                · exact middle_leaf_45 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree1 hDthree2
              · exact middle_leaf_44 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                  hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree0 hDthree1
            · exact middle_leaf_43 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                hcut3 (le_of_lt (lt_of_not_ge hcut4)) hDthree0
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
            · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
              · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                · rcases hsplit (3 * a) with hLthree4 | hDthree4
                  · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                    · exact middle_leaf_56 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree5
                    · exact middle_leaf_55 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree4 hDthree5
                  · exact middle_leaf_54 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree3 hDthree4
                · exact middle_leaf_53 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree2 hDthree3
              · exact middle_leaf_52 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                  (le_of_lt (lt_of_not_ge hcut3)) hLthree1 hDthree2
            · exact middle_leaf_51 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                (le_of_lt (lt_of_not_ge hcut3)) hLthree0 hDthree1
          · exact middle_leaf_50 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
              (le_of_lt (lt_of_not_ge hcut3)) hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
        · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
          · rcases hsplit (6 / 25) with hLthree3 | hDthree3
            · rcases hsplit (3 * a) with hLthree4 | hDthree4
              · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                · exact middle_leaf_63 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                    hLthree5
                · exact middle_leaf_62 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                    hLthree4 hDthree5
              · exact middle_leaf_61 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree3 hDthree4
            · exact middle_leaf_60 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree2
                hDthree3
          · exact middle_leaf_59 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree1
              hDthree2
        · exact middle_leaf_58 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree0
            hDthree1
      · exact middle_leaf_57 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hDthree0
  · by_cases hcut1 : 0 ≤ (a + 2 * w / 3 - 19 / 150)
    · by_cases hcut2 : 0 ≤ (a + 48 * w / 97 - 12 / 97)
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
          · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
            · rcases hsplit (6 / 25) with hLthree3 | hDthree3
              · rcases hsplit (3 * a) with hLthree4 | hDthree4
                · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                  · exact middle_leaf_70 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      hcut2 hLthree5
                  · exact middle_leaf_69 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      hcut2 hLthree4 hDthree5
                · exact middle_leaf_68 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                    hcut2 hLthree3 hDthree4
              · exact middle_leaf_67 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2
                  hLthree2 hDthree3
            · exact middle_leaf_66 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2
                hLthree1 hDthree2
          · exact middle_leaf_65 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2
              hLthree0 hDthree1
        · exact middle_leaf_64 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2
            hDthree0
      · by_cases hcut3 : 0 ≤ (-7 * a / 8 - w + 47 / 336)
        · by_cases hcut4 : 0 ≤ (a + 6 * w / 7 - 1 / 7)
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
              · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                  · rcases hsplit (3 * a) with hLthree4 | hDthree4
                    · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                      · exact middle_leaf_77 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hLthree5
                      · exact middle_leaf_76 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hLthree4 hDthree5
                    · exact middle_leaf_75 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                        (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hLthree3 hDthree4
                  · exact middle_leaf_74 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hLthree2 hDthree3
                · exact middle_leaf_73 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                    (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hLthree1 hDthree2
              · exact middle_leaf_72 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hLthree0 hDthree1
            · exact middle_leaf_71 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                (le_of_lt (lt_of_not_ge hcut2)) hcut3 hcut4 hDthree0
          · by_cases hcut5 : 0 ≤ (a + 4 * w / 7 - 37 / 294)
            · rcases hsplit (2 * a) with hLthree0 | hDthree0
              · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
                · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                  · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                    · rcases hsplit (3 * a) with hLthree4 | hDthree4
                      · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                        · exact middle_leaf_84 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                            hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                            hcut4)) hcut5 hLthree5
                        · exact middle_leaf_83 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                            hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                            hcut4)) hcut5 hLthree4 hDthree5
                      · exact middle_leaf_82 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) hcut5 hLthree3 hDthree4
                    · exact middle_leaf_81 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                        (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hcut5
                        hLthree2 hDthree3
                  · exact middle_leaf_80 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hcut5
                      hLthree1 hDthree2
                · exact middle_leaf_79 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                    (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hcut5
                    hLthree0 hDthree1
              · exact middle_leaf_78 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hcut5
                  hDthree0
            · by_cases hcut6 : 0 ≤ (a + 24 * w / 43 - 37 / 301)
              · by_cases hcut7 : 0 ≤ (a + 20 * w / 31 - 4 / 31)
                · by_cases hcut8 : 0 ≤ (a + 12 * w / 17 - 79 / 595)
                  · rcases hsplit (2 * a) with hLthree0 | hDthree0
                    · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
                      · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                        · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                          · rcases hsplit (3 * a) with hLthree4 | hDthree4
                            · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                              · exact middle_leaf_91 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                  hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                  (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7
                                  hcut8 hLthree5
                              · exact middle_leaf_90 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                  hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                  (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7
                                  hcut8 hLthree4 hDthree5
                            · exact middle_leaf_89 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7
                                hcut8 hLthree3 hDthree4
                          · exact middle_leaf_88 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                              hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                              hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7 hcut8 hLthree2
                              hDthree3
                        · exact middle_leaf_87 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                            hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                            hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7 hcut8 hLthree1
                            hDthree2
                      · exact middle_leaf_86 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7 hcut8 hLthree0
                          hDthree1
                    · exact middle_leaf_85 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                        (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4))
                        (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7 hcut8 hDthree0
                  · by_cases hcut9 : 0 ≤ (-a / 2 - w + 1 / 10)
                    · rcases hsplit (2 * a) with hLthree0 | hDthree0
                      · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
                        · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                          · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                            · rcases hsplit (3 * a) with hLthree4 | hDthree4
                              · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                                · exact middle_leaf_98 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                    hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                    (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6
                                    hcut7 (le_of_lt (lt_of_not_ge hcut8)) hcut9 hLthree5
                                · exact middle_leaf_97 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                    hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                    (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6
                                    hcut7 (le_of_lt (lt_of_not_ge hcut8)) hcut9 hLthree4 hDthree5
                              · exact middle_leaf_96 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                  hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                  (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7
                                  (le_of_lt (lt_of_not_ge hcut8)) hcut9 hLthree3 hDthree4
                            · exact middle_leaf_95 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7
                                (le_of_lt (lt_of_not_ge hcut8)) hcut9 hLthree2 hDthree3
                          · exact middle_leaf_94 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                              hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                              hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7 (le_of_lt
                              (lt_of_not_ge hcut8)) hcut9 hLthree1 hDthree2
                        · exact middle_leaf_93 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                            hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                            hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7 (le_of_lt
                            (lt_of_not_ge hcut8)) hcut9 hLthree0 hDthree1
                      · exact middle_leaf_92 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7 (le_of_lt
                          (lt_of_not_ge hcut8)) hcut9 hDthree0
                    · rcases hsplit (2 * a) with hLthree0 | hDthree0
                      · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
                        · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                          · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                            · rcases hsplit (3 * a) with hLthree4 | hDthree4
                              · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                                · exact middle_leaf_105 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                    hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                    (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6
                                    hcut7 (le_of_lt (lt_of_not_ge hcut8)) (le_of_lt (lt_of_not_ge
                                    hcut9)) hLthree5
                                · exact middle_leaf_104 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                    hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                    (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6
                                    hcut7 (le_of_lt (lt_of_not_ge hcut8)) (le_of_lt (lt_of_not_ge
                                    hcut9)) hLthree4 hDthree5
                              · exact middle_leaf_103 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                  hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                  (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7
                                  (le_of_lt (lt_of_not_ge hcut8)) (le_of_lt (lt_of_not_ge hcut9))
                                  hLthree3 hDthree4
                            · exact middle_leaf_102 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7
                                (le_of_lt (lt_of_not_ge hcut8)) (le_of_lt (lt_of_not_ge hcut9))
                                hLthree2 hDthree3
                          · exact middle_leaf_101 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                              hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                              hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7 (le_of_lt
                              (lt_of_not_ge hcut8)) (le_of_lt (lt_of_not_ge hcut9)) hLthree1
                              hDthree2
                        · exact middle_leaf_100 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                            hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                            hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7 (le_of_lt
                            (lt_of_not_ge hcut8)) (le_of_lt (lt_of_not_ge hcut9)) hLthree0 hDthree1
                      · exact middle_leaf_99 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 hcut7 (le_of_lt
                          (lt_of_not_ge hcut8)) (le_of_lt (lt_of_not_ge hcut9)) hDthree0
                · rcases hsplit (2 * a) with hLthree0 | hDthree0
                  · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
                    · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                      · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                        · rcases hsplit (3 * a) with hLthree4 | hDthree4
                          · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                            · exact middle_leaf_112 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6
                                (le_of_lt (lt_of_not_ge hcut7)) hLthree5
                            · exact middle_leaf_111 rows hlo hhi gates (le_of_lt (lt_of_not_ge
                                hcut0)) hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt
                                (lt_of_not_ge hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6
                                (le_of_lt (lt_of_not_ge hcut7)) hLthree4 hDthree5
                          · exact middle_leaf_110 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                              hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                              hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 (le_of_lt (lt_of_not_ge
                              hcut7)) hLthree3 hDthree4
                        · exact middle_leaf_109 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                            hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                            hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 (le_of_lt (lt_of_not_ge
                            hcut7)) hLthree2 hDthree3
                      · exact middle_leaf_108 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hcut6 (le_of_lt (lt_of_not_ge
                          hcut7)) hLthree1 hDthree2
                    · exact middle_leaf_107 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                        (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4))
                        (le_of_lt (lt_of_not_ge hcut5)) hcut6 (le_of_lt (lt_of_not_ge hcut7))
                        hLthree0 hDthree1
                  · exact middle_leaf_106 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4))
                      (le_of_lt (lt_of_not_ge hcut5)) hcut6 (le_of_lt (lt_of_not_ge hcut7)) hDthree0
              · rcases hsplit (2 * a) with hLthree0 | hDthree0
                · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
                  · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
                    · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                      · rcases hsplit (3 * a) with hLthree4 | hDthree4
                        · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                          · exact middle_leaf_119 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                              hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                              hcut4)) (le_of_lt (lt_of_not_ge hcut5)) (le_of_lt (lt_of_not_ge
                              hcut6)) hLthree5
                          · exact middle_leaf_118 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                              hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                              hcut4)) (le_of_lt (lt_of_not_ge hcut5)) (le_of_lt (lt_of_not_ge
                              hcut6)) hLthree4 hDthree5
                        · exact middle_leaf_117 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                            hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                            hcut4)) (le_of_lt (lt_of_not_ge hcut5)) (le_of_lt (lt_of_not_ge hcut6))
                            hLthree3 hDthree4
                      · exact middle_leaf_116 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          hcut1 (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) (le_of_lt (lt_of_not_ge hcut5)) (le_of_lt (lt_of_not_ge hcut6))
                          hLthree2 hDthree3
                    · exact middle_leaf_115 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                        (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4))
                        (le_of_lt (lt_of_not_ge hcut5)) (le_of_lt (lt_of_not_ge hcut6)) hLthree1
                        hDthree2
                  · exact middle_leaf_114 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4))
                      (le_of_lt (lt_of_not_ge hcut5)) (le_of_lt (lt_of_not_ge hcut6)) hLthree0
                      hDthree1
                · exact middle_leaf_113 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                    (le_of_lt (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) (le_of_lt
                    (lt_of_not_ge hcut5)) (le_of_lt (lt_of_not_ge hcut6)) hDthree0
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
            · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
              · rcases hsplit (6 / 25) with hLthree3 | hDthree3
                · rcases hsplit (3 * a) with hLthree4 | hDthree4
                  · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                    · exact middle_leaf_126 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                        (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree5
                    · exact middle_leaf_125 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                        (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree4
                        hDthree5
                  · exact middle_leaf_124 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree3
                      hDthree4
                · exact middle_leaf_123 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                    (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree2
                    hDthree3
              · exact middle_leaf_122 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree1 hDthree2
            · exact middle_leaf_121 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                (le_of_lt (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree0 hDthree1
          · exact middle_leaf_120 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 (le_of_lt
              (lt_of_not_ge hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
        · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
          · rcases hsplit (6 / 25) with hLthree3 | hDthree3
            · rcases hsplit (3 * a) with hLthree4 | hDthree4
              · rcases hsplit (2 * a + 2 * w) with hLthree5 | hDthree5
                · exact middle_leaf_133 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                    (lt_of_not_ge hcut1)) hLthree5
                · exact middle_leaf_132 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                    (lt_of_not_ge hcut1)) hLthree4 hDthree5
              · exact middle_leaf_131 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                  (lt_of_not_ge hcut1)) hLthree3 hDthree4
            · exact middle_leaf_130 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                (lt_of_not_ge hcut1)) hLthree2 hDthree3
          · exact middle_leaf_129 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
              (lt_of_not_ge hcut1)) hLthree1 hDthree2
        · exact middle_leaf_128 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
            (lt_of_not_ge hcut1)) hLthree0 hDthree1
      · exact middle_leaf_127 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
          (lt_of_not_ge hcut1)) hDthree0

end Erdos361.Reciprocal
