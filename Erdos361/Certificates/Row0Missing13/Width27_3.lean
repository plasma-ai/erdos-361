module

public import Erdos361.Certificates.Row0Missing13.WidthChecker

/-! # Width certificates at order 27 and target 3

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- The width split tree for support mask 4329637. -/
def widthTree27_3_4329637 : WidthTree :=
  .split 0 0 [0, 2, 2, 2, 2, 22]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 5 5),
      (3, .translation 12 12),
      (6, .translation 7 17),
      (6, .translation 2 22),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 6 [
      (2, .translation 2 22),
      (2, .tail 0 0 [0, 2, 2, 2, 2, 22]),
      (3, .translation 5 5),
      (2, .translation 12 17),
      (2, .translation 12 12),
      (4, .translation 7 17),
      (2, .translation 7 22),
      (6, .sumAux) ])

/-- The kernel check for support mask 4329637. -/
theorem widthTree27_3_4329637_ok : WidthTree.check 27 3 [0, 2, 5, 7, 12, 17, 22] widthTree27_3_4329637 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
