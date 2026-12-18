module

public import Erdos361.UpperBound.Rows.Row6.O2MiddleRows
import Erdos361.Exact.FinalDonor14Cell03Leaves1
import Erdos361.Exact.FinalDonor14Cell03Leaves2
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

open Erdos361.Reciprocal.O2MiddleCertificatesCell03

theorem o2_middle_cell_3 (rows : O2MiddleRows P a p w)
    (gates : O2MiddleGates a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) < 3 / 28 := by
  by_cases hcut0 : 0 ≤ (-a / 2 + w)
  · by_cases hcut1 : 0 ≤ (a + 6 * w / 7 - 1 / 7)
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
        · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
          · rcases hsplit (6 / 25) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact middle_leaf_6 rows hlo hhi gates hcut0 hcut1 hLthree4
              · exact middle_leaf_5 rows hlo hhi gates hcut0 hcut1 hLthree3 hDthree4
            · exact middle_leaf_4 rows hlo hhi gates hcut0 hcut1 hLthree2 hDthree3
          · exact middle_leaf_3 rows hlo hhi gates hcut0 hcut1 hLthree1 hDthree2
        · exact middle_leaf_2 rows hlo hhi gates hcut0 hcut1 hLthree0 hDthree1
      · exact middle_leaf_1 rows hlo hhi gates hcut0 hcut1 hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
        · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
          · rcases hsplit (6 / 25) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact middle_leaf_12 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree4
              · exact middle_leaf_11 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree3 hDthree4
            · exact middle_leaf_10 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree2
                hDthree3
          · exact middle_leaf_9 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree1
              hDthree2
        · exact middle_leaf_8 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree0
            hDthree1
      · exact middle_leaf_7 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hDthree0
  · rcases hsplit (2 * a) with hLthree0 | hDthree0
    · rcases hsplit (2 * a + w / 4) with hLthree1 | hDthree1
      · rcases hsplit (2 * a + w / 2) with hLthree2 | hDthree2
        · rcases hsplit (6 / 25) with hLthree3 | hDthree3
          · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
            · exact middle_leaf_18 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree4
            · exact middle_leaf_17 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree3
                hDthree4
          · exact middle_leaf_16 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree2
              hDthree3
        · exact middle_leaf_15 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree1 hDthree2
      · exact middle_leaf_14 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree0 hDthree1
    · exact middle_leaf_13 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hDthree0

end Erdos361.Reciprocal
