module

public import Erdos361.Certificates.Row0Missing13.WidthChecker

/-! # Width certificates at order 9 and target 3

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- The width split tree for support mask 5. -/
def widthTree9_3_5 : WidthTree :=
  .split 0 0 [2, 2, 2, 2, 2, 2]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 2 2),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 6 [
      (2, .sumAux),
      (1, .tail 0 0 [2, 2, 2, 2, 2, 2]),
      (4, .siteOffset 0),
      (4, .slack) ])

/-- The kernel check for support mask 5. -/
theorem widthTree9_3_5_ok : WidthTree.check 9 3 [0, 2] widthTree9_3_5 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
