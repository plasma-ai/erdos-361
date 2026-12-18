module

public import Erdos361.Certificates.Row25Missing13.WidthChecker

/-! # Width certificates at order 9 and target 3

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- The width split tree for support mask 5. -/
def widthTree9_3_5 : WidthTree :=
  .split 0 0 [2, 2, 2, 2, 2, 2]
    (.dual 78 [
      (26, .light 0 0),
      (39, .translation 2 2),
      (26, .siteOffset 0),
      (78, .sumAux),
      (71, .shift) ])
    (.dual 78 [
      (26, .sumAux),
      (13, .tail 0 0 [2, 2, 2, 2, 2, 2]),
      (52, .siteOffset 0),
      (52, .slack),
      (6, .shift) ])

/-- The kernel check for support mask 5. -/
theorem widthTree9_3_5_ok : WidthTree.check 9 3 [0, 2] widthTree9_3_5 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
