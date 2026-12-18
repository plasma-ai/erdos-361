module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-six shifted supports of three labels at 1/6, order 11, target 1, level 2 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6TriplesTop

/-- The branch certificates of order 11 and target 1, level 2. -/
def certs11_1_l2 : List (List Branch) := [
  [.dual 5 [(⟨0, 0, 1, []⟩, 5), (⟨0, 1, 1, []⟩, 5), (⟨4, 0, 0, [2, 2, 2, 2, 2]⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨3, 1, 4, [2, 2, 2, 2]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨2, 0, 2, [1]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨2, 0, 2, [1]⟩, .strict ⟨1, 0, 0, [2, 2]⟩],
  [.dual 4 [(⟨0, 0, 1, []⟩, 4), (⟨0, 6, 1, []⟩, 3), (⟨4, 0, 0, [1, 1, 1, 1, 6]⟩, 1)], .dual 65 [(⟨0, 0, 1, []⟩, 65), (⟨3, 6, 13, []⟩, 2), (⟨3, 6, 3, [1, 1, 1, 1, 1]⟩, 13)], .strict ⟨1, 0, 0, [1, 1]⟩, .strict ⟨1, 0, 0, [1, 6]⟩, .strict ⟨2, 0, 2, [6, 6]⟩, .strict ⟨2, 0, 2, [6, 6]⟩, .strict ⟨2, 0, 2, [6, 6]⟩, .strict ⟨2, 0, 2, [6, 6]⟩],
  [.dual 30 [(⟨0, 0, 1, []⟩, 30), (⟨4, 0, 0, [9, 9, 9, 9, 9]⟩, 6), (⟨4, 0, 0, [2, 2, 2, 2, 2, 2]⟩, 5)], .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨2, 0, 2, [9, 9, 9, 9, 9]⟩, .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨2, 0, 2, [9, 9, 9, 9, 9]⟩, .strict ⟨1, 0, 0, [9, 9]⟩],
  [.dual 30 [(⟨0, 0, 1, []⟩, 30), (⟨4, 0, 0, [8, 8, 8, 8, 8]⟩, 6), (⟨4, 0, 0, [3, 3, 3, 3, 3, 3]⟩, 5)], .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [3, 3]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨2, 0, 2, [3, 3, 3, 3]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [3, 3]⟩, .strict ⟨1, 0, 0, [8, 8]⟩],
  [.dual 30 [(⟨0, 0, 1, []⟩, 30), (⟨4, 0, 0, [7, 7, 7, 7, 7, 7]⟩, 5), (⟨4, 0, 0, [4, 4, 4, 4, 4]⟩, 6)], .strict ⟨1, 0, 0, [7, 7]⟩, .strict ⟨1, 0, 0, [4, 4]⟩, .strict ⟨1, 0, 0, [7, 7]⟩, .strict ⟨2, 0, 2, [4, 4, 4]⟩, .strict ⟨1, 0, 0, [7, 7]⟩, .strict ⟨1, 0, 0, [4, 4]⟩, .strict ⟨1, 0, 0, [7, 7]⟩],
  [.dual 5 [(⟨0, 0, 1, []⟩, 5), (⟨0, 4, 1, []⟩, 5), (⟨4, 0, 0, [8, 8, 8, 8, 8]⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨3, 4, 3, []⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨2, 0, 2, [4, 8]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨2, 0, 2, [4, 8]⟩, .strict ⟨1, 0, 0, [8, 8]⟩],
  [.dual 4 [(⟨0, 0, 1, []⟩, 4), (⟨0, 5, 1, []⟩, 3), (⟨4, 0, 0, [5, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨3, 5, 3, [10, 10, 10]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨2, 0, 2, [5, 10, 10, 10, 10]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨2, 0, 2, [5, 10, 10, 10, 10]⟩, .strict ⟨1, 0, 0, [10, 10]⟩],
  [.dual 5 [(⟨0, 0, 1, []⟩, 5), (⟨0, 10, 1, []⟩, 5), (⟨4, 0, 0, [9, 9, 9, 9, 9]⟩, 1)], .strict ⟨3, 10, 10, []⟩, .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨3, 10, 10, []⟩, .strict ⟨2, 0, 2, [9, 9, 9, 9, 9]⟩, .strict ⟨2, 0, 2, [10, 10, 10, 10, 10, 10, 10, 10, 10, 10]⟩, .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨2, 0, 2, [10, 10, 10, 10, 10, 10, 10, 10, 10, 10]⟩]
]

/-- The certificates of level 2 pass the check. -/
theorem group11_1_l2 :
    Kernel.checkAll 11 1 1 12 1 52
      (Kernel.lps 11 1 4 false (Kernel.level 11 1 4 false 2))
      certs11_1_l2 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band6TriplesTop
