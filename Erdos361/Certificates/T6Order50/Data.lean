module

public import Erdos361.Certificates.T6Order50.CoreData
import Mathlib.Tactic.IntervalCases

/-! # Order-50 data (generated) -/

@[expose] public section

namespace Erdos361.Certificates.T6Order50

/-- The checked odd leaves, partitioned by their least label. -/
def seedLeaves : ℕ → List (List ℕ)
  | 0 => [[16, 15, 14, 13, 4, 3, 2, 1, 0],
     [24, 23, 22, 21, 4, 3, 2, 1, 0],
     [16, 15, 14, 13, 12, 3, 2, 1, 0],
     [24, 15, 14, 13, 12, 3, 2, 1, 0],
     [24, 23, 22, 21, 20, 3, 2, 1, 0],
     [24, 23, 22, 21, 20, 19, 2, 1, 0],
     [22, 18, 15, 11, 8, 7, 4, 1, 0],
     [22, 19, 18, 15, 11, 8, 4, 1, 0],
     [20, 19, 14, 13, 8, 7, 6, 1, 0],
     [20, 19, 14, 13, 12, 7, 6, 1, 0],
     [20, 19, 18, 13, 12, 7, 6, 1, 0],
     [24, 19, 18, 13, 12, 7, 6, 1, 0],
     [24, 23, 22, 21, 20, 19, 18, 1, 0],
     [20, 18, 16, 11, 9, 7, 4, 2, 0],
     [20, 18, 16, 13, 11, 9, 4, 2, 0],
     [23, 21, 19, 17, 15, 13, 4, 2, 0],
     [23, 18, 16, 14, 11, 9, 7, 2, 0],
     [23, 20, 18, 16, 11, 9, 7, 2, 0],
     [23, 21, 19, 17, 15, 13, 11, 2, 0],
     [24, 21, 20, 16, 12, 8, 4, 3, 0],
     [22, 19, 17, 14, 11, 8, 6, 3, 0],
     [22, 20, 17, 14, 11, 8, 6, 3, 0],
     [22, 20, 17, 14, 11, 9, 6, 3, 0],
     [23, 20, 17, 14, 11, 9, 6, 3, 0],
     [22, 19, 18, 15, 12, 9, 6, 3, 0],
     [22, 21, 18, 15, 12, 9, 6, 3, 0],
     [24, 21, 18, 15, 12, 9, 6, 3, 0],
     [22, 18, 15, 14, 11, 8, 7, 4, 0],
     [21, 17, 16, 13, 12, 9, 8, 4, 0],
     [21, 20, 17, 16, 13, 12, 8, 4, 0],
     [24, 21, 20, 17, 16, 12, 8, 4, 0],
     [24, 23, 16, 15, 14, 8, 7, 6, 0],
     [24, 23, 17, 16, 15, 8, 7, 6, 0],
     [24, 23, 17, 16, 15, 9, 8, 7, 0],
     [23, 21, 19, 17, 15, 13, 11, 9, 0]]
  | 1 => [[17, 16, 15, 14, 13, 4, 3, 2, 1],
     [20, 19, 18, 12, 11, 10, 3, 2, 1],
     [23, 22, 19, 18, 14, 10, 6, 2, 1],
     [24, 19, 17, 15, 10, 8, 6, 3, 1],
     [24, 19, 17, 15, 12, 10, 8, 3, 1],
     [24, 21, 19, 17, 12, 10, 8, 3, 1],
     [24, 22, 20, 18, 16, 14, 12, 3, 1],
     [23, 20, 17, 14, 11, 8, 7, 4, 1],
     [23, 20, 17, 14, 11, 10, 7, 4, 1],
     [24, 21, 18, 15, 12, 10, 7, 4, 1],
     [23, 20, 17, 14, 13, 10, 7, 4, 1],
     [24, 21, 18, 15, 13, 10, 7, 4, 1],
     [23, 20, 17, 16, 13, 10, 7, 4, 1],
     [22, 19, 18, 15, 12, 11, 8, 4, 1],
     [24, 22, 19, 17, 15, 10, 8, 6, 1],
     [24, 22, 20, 18, 16, 14, 12, 10, 1]]
  | 2 => [[22, 21, 16, 15, 10, 9, 4, 3, 2],
     [20, 19, 18, 12, 11, 10, 4, 3, 2],
     [21, 20, 19, 12, 11, 10, 4, 3, 2],
     [21, 20, 19, 13, 12, 11, 4, 3, 2],
     [24, 20, 17, 13, 10, 9, 6, 3, 2],
     [24, 21, 18, 15, 12, 9, 6, 3, 2],
     [24, 21, 20, 17, 13, 10, 6, 3, 2],
     [24, 21, 18, 15, 13, 10, 7, 4, 2],
     [24, 21, 18, 16, 13, 10, 7, 4, 2],
     [23, 19, 15, 14, 11, 10, 7, 6, 2],
     [24, 20, 17, 16, 13, 10, 9, 6, 2],
     [24, 23, 20, 17, 16, 13, 9, 6, 2],
     [23, 19, 18, 15, 14, 11, 10, 6, 2],
     [23, 22, 19, 18, 15, 14, 10, 6, 2]]
  | 3 => [[23, 22, 17, 16, 11, 10, 9, 4, 3],
     [23, 22, 17, 16, 15, 10, 9, 4, 3],
     [23, 22, 21, 16, 15, 10, 9, 4, 3]]
  | 4 => []
  | 5 => []
  | 6 => [[14, 13, 12, 11, 10, 9, 8, 7, 6],
     [22, 21, 20, 19, 10, 9, 8, 7, 6],
     [22, 21, 20, 19, 18, 9, 8, 7, 6],
     [24, 23, 22, 16, 15, 14, 8, 7, 6],
     [22, 20, 18, 16, 14, 12, 10, 8, 6]]
  | 7 => [[15, 14, 13, 12, 11, 10, 9, 8, 7],
     [23, 22, 21, 20, 11, 10, 9, 8, 7],
     [23, 22, 21, 20, 19, 10, 9, 8, 7],
     [23, 21, 19, 17, 15, 13, 11, 9, 7]]
  | 8 => [[16, 15, 14, 13, 12, 11, 10, 9, 8],
     [24, 22, 20, 18, 16, 14, 12, 10, 8]]
  | 9 => [[17, 16, 15, 14, 13, 12, 11, 10, 9]]
  | 10 => []
  | 11 => []
  | 12 => []
  | 13 => []
  | 14 => []
  | 15 => []
  | 16 => []
  | _ => []

/-- All odd leaves of the search. -/
def oddLeaves : List (List ℕ) := (List.range 17).flatMap seedLeaves

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The kernel check for least odd label 0. -/
theorem checkedSeed0 :
    search 8 1 [0] (doubleBits [0]) = seedLeaves 0 := by
  decide +kernel

/-- The kernel check for least odd label 1. -/
theorem checkedSeed1 :
    search 8 2 [1] (doubleBits [1]) = seedLeaves 1 := by
  decide +kernel

/-- The kernel check for least odd label 2. -/
theorem checkedSeed2 :
    search 8 3 [2] (doubleBits [2]) = seedLeaves 2 := by
  decide +kernel

/-- The kernel check for least odd label 3. -/
theorem checkedSeed3 :
    search 8 4 [3] (doubleBits [3]) = seedLeaves 3 := by
  decide +kernel

/-- The kernel check for least odd label 4. -/
theorem checkedSeed4 :
    search 8 5 [4] (doubleBits [4]) = seedLeaves 4 := by
  decide +kernel

/-- The kernel check for least odd label 5. -/
theorem checkedSeed5 :
    search 8 6 [5] (doubleBits [5]) = seedLeaves 5 := by
  decide +kernel

/-- The kernel check for least odd label 6. -/
theorem checkedSeed6 :
    search 8 7 [6] (doubleBits [6]) = seedLeaves 6 := by
  decide +kernel

/-- The kernel check for least odd label 7. -/
theorem checkedSeed7 :
    search 8 8 [7] (doubleBits [7]) = seedLeaves 7 := by
  decide +kernel

/-- The kernel check for least odd label 8. -/
theorem checkedSeed8 :
    search 8 9 [8] (doubleBits [8]) = seedLeaves 8 := by
  decide +kernel

/-- The kernel check for least odd label 9. -/
theorem checkedSeed9 :
    search 8 10 [9] (doubleBits [9]) = seedLeaves 9 := by
  decide +kernel

/-- The kernel check for least odd label 10. -/
theorem checkedSeed10 :
    search 8 11 [10] (doubleBits [10]) = seedLeaves 10 := by
  decide +kernel

/-- The kernel check for least odd label 11. -/
theorem checkedSeed11 :
    search 8 12 [11] (doubleBits [11]) = seedLeaves 11 := by
  decide +kernel

/-- The kernel check for least odd label 12. -/
theorem checkedSeed12 :
    search 8 13 [12] (doubleBits [12]) = seedLeaves 12 := by
  decide +kernel

/-- The kernel check for least odd label 13. -/
theorem checkedSeed13 :
    search 8 14 [13] (doubleBits [13]) = seedLeaves 13 := by
  decide +kernel

/-- The kernel check for least odd label 14. -/
theorem checkedSeed14 :
    search 8 15 [14] (doubleBits [14]) = seedLeaves 14 := by
  decide +kernel

/-- The kernel check for least odd label 15. -/
theorem checkedSeed15 :
    search 8 16 [15] (doubleBits [15]) = seedLeaves 15 := by
  decide +kernel

/-- The kernel check for least odd label 16. -/
theorem checkedSeed16 :
    search 8 17 [16] (doubleBits [16]) = seedLeaves 16 := by
  decide +kernel

/-- Each admissible least label gives precisely its checked leaves. -/
theorem checkedSeed {r : ℕ} (hr : r < 17) :
    search 8 (r + 1) [r] (doubleBits [r]) = seedLeaves r := by
  interval_cases r
  · exact checkedSeed0
  · exact checkedSeed1
  · exact checkedSeed2
  · exact checkedSeed3
  · exact checkedSeed4
  · exact checkedSeed5
  · exact checkedSeed6
  · exact checkedSeed7
  · exact checkedSeed8
  · exact checkedSeed9
  · exact checkedSeed10
  · exact checkedSeed11
  · exact checkedSeed12
  · exact checkedSeed13
  · exact checkedSeed14
  · exact checkedSeed15
  · exact checkedSeed16

/-- The reconstructed cores give precisely the 14 listed cores. -/
theorem checkedCores : survivingCores oddLeaves = cores := by
  decide +kernel

end Erdos361.Certificates.T6Order50
