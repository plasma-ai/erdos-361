module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports of three labels, order 13, target 1, level 2 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Triples

/-- The branch certificates of order 13 and target 1, level 2. -/
def certs13_1_l2 : List (List Branch) := [
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨0, 1, 1, []⟩, 6), (⟨4, 0, 0, [2, 2, 2, 2, 2, 2]⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨3, 1, 4, [2, 2, 2, 2, 2]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨2, 0, 2, [1]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨2, 0, 2, [1]⟩, .strict ⟨1, 0, 0, [2, 2]⟩],
  [.dual 5 [(⟨0, 0, 1, []⟩, 5), (⟨0, 7, 1, []⟩, 4), (⟨4, 0, 0, [1, 1, 1, 1, 1, 7]⟩, 1)], .dual 30 [(⟨0, 0, 1, []⟩, 30), (⟨3, 7, 15, []⟩, 1), (⟨3, 7, 3, [1, 1, 1, 1, 1, 1]⟩, 5)], .strict ⟨1, 0, 0, [1, 1]⟩, .strict ⟨1, 0, 0, [1, 7]⟩, .strict ⟨2, 0, 2, [7, 7]⟩, .strict ⟨2, 0, 2, [7, 7]⟩, .strict ⟨2, 0, 2, [7, 7]⟩, .strict ⟨2, 0, 2, [7, 7]⟩],
  [.dual 42 [(⟨0, 0, 1, []⟩, 42), (⟨4, 0, 0, [11, 11, 11, 11, 11, 11]⟩, 7), (⟨4, 0, 0, [2, 2, 2, 2, 2, 2, 2]⟩, 6)], .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨2, 0, 2, [11, 11, 11, 11, 11, 11]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨2, 0, 2, [11, 11, 11, 11, 11, 11]⟩, .strict ⟨1, 0, 0, [11, 11]⟩],
  [.dual 42 [(⟨0, 0, 1, []⟩, 42), (⟨4, 0, 0, [10, 10, 10, 10, 10, 10]⟩, 7), (⟨4, 0, 0, [3, 3, 3, 3, 3, 3, 3]⟩, 6)], .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨1, 0, 0, [3, 3]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨2, 0, 2, [10, 10, 10, 10]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨2, 0, 2, [10, 10, 10, 10]⟩, .strict ⟨1, 0, 0, [10, 10]⟩],
  [.dual 42 [(⟨0, 0, 1, []⟩, 42), (⟨4, 0, 0, [8, 8, 8, 8, 8, 8, 8]⟩, 6), (⟨4, 0, 0, [5, 5, 5, 5, 5, 5]⟩, 7)], .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨2, 0, 2, [8, 8, 8, 8, 8]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨2, 0, 2, [8, 8, 8, 8, 8]⟩, .strict ⟨1, 0, 0, [8, 8]⟩],
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨0, 9, 1, []⟩, 6), (⟨4, 0, 0, [5, 5, 5, 5, 5, 5]⟩, 1)], .strict ⟨3, 9, 3, []⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨3, 9, 3, []⟩, .strict ⟨2, 0, 2, [9, 9, 9]⟩, .strict ⟨2, 0, 2, [9, 9, 9]⟩, .strict ⟨2, 0, 2, [9, 9, 9]⟩, .strict ⟨2, 0, 2, [9, 9, 9]⟩],
  [.dual 5 [(⟨0, 0, 1, []⟩, 5), (⟨0, 6, 1, []⟩, 4), (⟨4, 0, 0, [6, 12, 12, 12, 12, 12]⟩, 1)], .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨3, 6, 3, [12, 12, 12, 12]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨2, 0, 2, [6, 12, 12, 12, 12, 12]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨2, 0, 2, [6, 12, 12, 12, 12, 12]⟩, .strict ⟨1, 0, 0, [12, 12]⟩],
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨0, 12, 1, []⟩, 6), (⟨4, 0, 0, [11, 11, 11, 11, 11, 11]⟩, 1)], .strict ⟨3, 12, 12, []⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨3, 12, 12, []⟩, .strict ⟨2, 0, 2, [11, 11, 11, 11, 11, 11]⟩, .strict ⟨2, 0, 2, [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨2, 0, 2, [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]⟩]
]

/-- The certificates of level 2 pass the check. -/
theorem group13_1_l2 :
    Kernel.checkAll 13 1 1 14 1 78
      (Kernel.lps 13 1 5 false (Kernel.level 13 1 5 false 2))
      certs13_1_l2 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Triples
