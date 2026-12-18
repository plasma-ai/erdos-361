module

public import Erdos361.Certificates.Row25Missing13.WidthChecker

/-! # Width certificates at order 39 and target 3

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- The width split tree for support mask 36578796081. -/
def widthTree39_3_36578796081 : WidthTree :=
  .split 0 0 [5, 5, 5, 5, 22]
    (.dual 5 [
      (3, .light 0 0),
      (3, .siteOffset 26),
      (4, .translation 4 13),
      (5, .translation 9 18),
      (5, .translation 5 22),
      (1, .translation 4 26),
      (5, .translation 31 35),
      (1, .translation 13 26),
      (5, .sumAux),
      (18, .shift) ])
    (.dual 14 [
      (18, .shift),
      (3, .translation 22 22),
      (8, .tail 0 0 [5, 5, 5, 5, 22]),
      (5, .translation 9 35),
      (12, .translation 4 13),
      (9, .translation 9 31),
      (2, .translation 4 26),
      (10, .translation 18 26),
      (5, .translation 31 35),
      (4, .translation 18 35),
      (2, .translation 13 26),
      (14, .sumAux) ])

/-- The kernel check for support mask 36578796081. -/
theorem widthTree39_3_36578796081_ok : WidthTree.check 39 3 [0, 4, 5, 9, 13, 18, 22, 26, 31, 35] widthTree39_3_36578796081 = true := by
  decide +kernel

/-- The width split tree for support mask 77385966737. -/
def widthTree39_3_77385966737 : WidthTree :=
  .split 0 0 [4, 4, 7, 7, 20]
    (.dual 5 [
      (3, .light 0 0),
      (4, .translation 4 13),
      (5, .translation 10 20),
      (5, .translation 7 23),
      (1, .translation 4 26),
      (5, .translation 33 36),
      (3, .siteOffset 26),
      (1, .translation 13 26),
      (5, .sumAux),
      (18, .shift) ])
    (.dual 6 [
      (6, .shift),
      (3, .tail 0 0 [4, 4, 7, 7, 20]),
      (2, .translation 23 23),
      (1, .translation 10 10),
      (6, .siteOffset 26),
      (4, .translation 10 20),
      (6, .translation 33 36),
      (2, .translation 7 23),
      (6, .siteOffset 13),
      (6, .slack) ])

/-- The kernel check for support mask 77385966737. -/
theorem widthTree39_3_77385966737_ok : WidthTree.check 39 3 [0, 4, 7, 10, 13, 20, 23, 26, 33, 36] widthTree39_3_77385966737 = true := by
  decide +kernel

/-- The width split tree for support mask 137791318037. -/
def widthTree39_3_137791318037 : WidthTree :=
  .split 0 0 [11, 11, 11, 11, 37]
    (.dual 10 [
      (6, .light 0 0),
      (2, .translation 4 26),
      (6, .siteOffset 26),
      (8, .translation 4 13),
      (10, .translation 11 24),
      (5, .translation 15 15),
      (10, .translation 2 28),
      (5, .translation 37 37),
      (2, .translation 13 26),
      (10, .sumAux),
      (36, .shift) ])
    (.dual 4 [
      (4, .sumAux),
      (2, .translation 4 26),
      (2, .translation 15 15),
      (2, .tail 0 0 [11, 11, 11, 11, 37]),
      (2, .translation 4 13),
      (1, .translation 24 24),
      (2, .translation 13 37),
      (4, .translation 2 28),
      (2, .translation 24 26),
      (7, .shift) ])

/-- The kernel check for support mask 137791318037. -/
theorem widthTree39_3_137791318037_ok : WidthTree.check 39 3 [0, 2, 4, 11, 13, 15, 24, 26, 28, 37] widthTree39_3_137791318037 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
