module

public import Erdos361.Certificates.Row0Missing13.WidthChecker

/-! # Width certificates at order 27 and target 9

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- The width split tree for support mask 1575943. -/
def widthTree27_9_1575943 : WidthTree :=
  .split 0 0 [1, 1, 1, 2, 2, 2]
    (.dual 3 [
      (1, .light 0 0),
      (3, .sumAux),
      (3, .translation 10 11),
      (3, .translation 1 20),
      (3, .translation 2 19),
      (1, .siteOffset 0) ])
    (.dual 3 [
      (2, .sumAux),
      (1, .tail 0 0 [1, 1, 1, 2, 2, 2]),
      (3, .translation 19 20),
      (3, .translation 10 11),
      (1, .siteOffset 0),
      (1, .slack) ])

/-- The kernel check for support mask 1575943. -/
theorem widthTree27_9_1575943_ok : WidthTree.check 27 9 [0, 1, 2, 10, 11, 19, 20] widthTree27_9_1575943 = true := by
  decide +kernel

/-- The width split tree for support mask 4393057. -/
def widthTree27_9_4393057 : WidthTree :=
  .split 0 0 [0, 5, 5, 5, 5, 16]
    (.dual 3 [
      (1, .light 0 0),
      (3, .sumAux),
      (3, .translation 5 16),
      (3, .translation 11 17),
      (3, .translation 6 22),
      (1, .siteOffset 0) ])
    (.dual 3 [
      (3, .sumAux),
      (1, .tail 0 0 [0, 5, 5, 5, 5, 16]),
      (1, .translation 16 16),
      (3, .translation 11 17),
      (3, .translation 6 22) ])

/-- The kernel check for support mask 4393057. -/
theorem widthTree27_9_4393057_ok : WidthTree.check 27 9 [0, 5, 6, 11, 16, 17, 22] widthTree27_9_4393057 = true := by
  decide +kernel

/-- The width split tree for support mask 5253141. -/
def widthTree27_9_5253141 : WidthTree :=
  .split 0 0 [2, 2, 2, 4, 4, 22]
    (.dual 3 [
      (1, .light 0 0),
      (3, .sumAux),
      (3, .translation 11 13),
      (3, .translation 2 22),
      (3, .translation 4 20),
      (1, .siteOffset 0) ])
    (.dual 3 [
      (2, .sumAux),
      (1, .tail 0 0 [2, 2, 2, 4, 4, 22]),
      (2, .translation 13 20),
      (1, .translation 11 13),
      (1, .translation 4 20),
      (2, .translation 11 22),
      (1, .siteOffset 0),
      (1, .slack) ])

/-- The kernel check for support mask 5253141. -/
theorem widthTree27_9_5253141_ok : WidthTree.check 27 9 [0, 2, 4, 11, 13, 20, 22] widthTree27_9_5253141 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
