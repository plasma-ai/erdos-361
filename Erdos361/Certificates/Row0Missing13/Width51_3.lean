module

public import Erdos361.Certificates.Row0Missing13.WidthChecker

/-! # Width certificates at order 51 and target 3

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- The width split tree for support mask 72654221086885. -/
def widthTree51_3_72654221086885 : WidthTree :=
  .split 34 34 [2, 2, 2, 2, 29]
    (.dual 2 [
      (1, .sumAux),
      (2, .translation 19 29),
      (1, .light 34 34),
      (1, .translation 7 7),
      (2, .translation 5 17),
      (1, .translation 24 24),
      (2, .translation 12 36),
      (1, .translation 41 41),
      (2, .translation 2 46),
      (2, .siteOffset 0),
      (1, .slack) ])
    (.dual 18 [
      (10, .translation 29 36),
      (2, .translation 17 36),
      (3, .translation 7 7),
      (2, .translation 5 34),
      (16, .translation 5 17),
      (9, .translation 24 24),
      (18, .translation 12 19),
      (8, .tail 34 34 [2, 2, 2, 2, 29]),
      (12, .translation 7 46),
      (9, .translation 41 41),
      (6, .translation 36 46),
      (18, .siteOffset 0),
      (18, .slack) ])

/-- The kernel check for support mask 72654221086885. -/
theorem widthTree51_3_72654221086885_ok : WidthTree.check 51 3 [0, 2, 5, 7, 12, 17, 19, 24, 29, 34, 36, 41, 46] widthTree51_3_72654221086885 = true := by
  decide +kernel

/-- The width split tree for support mask 106670621595745. -/
def widthTree51_3_106670621595745 : WidthTree :=
  .split 34 34 [6, 6, 6, 12, 12, 46]
    (.dual 2 [
      (1, .sumAux),
      (1, .light 34 34),
      (2, .translation 23 46),
      (1, .translation 11 11),
      (2, .translation 6 12),
      (2, .translation 5 17),
      (2, .translation 29 40),
      (2, .translation 28 45),
      (2, .siteOffset 0),
      (1, .slack) ])
    (.dual 10 [
      (10, .translation 11 28),
      (2, .translation 17 40),
      (4, .tail 34 34 [6, 6, 6, 12, 12, 46]),
      (8, .translation 5 17),
      (2, .translation 5 34),
      (10, .translation 23 29),
      (2, .translation 12 40),
      (5, .translation 45 45),
      (6, .translation 40 46),
      (10, .siteOffset 0),
      (10, .slack) ])

/-- The kernel check for support mask 106670621595745. -/
theorem widthTree51_3_106670621595745_ok : WidthTree.check 51 3 [0, 5, 6, 11, 12, 17, 23, 28, 29, 34, 40, 45, 46] widthTree51_3_106670621595745 = true := by
  decide +kernel

/-- The width split tree for support mask 149826782241329. -/
def widthTree51_3_149826782241329 : WidthTree :=
  .split 34 34 [4, 4, 4, 4, 21]
    (.dual 2 [
      (1, .sumAux),
      (1, .translation 4 4),
      (2, .translation 9 13),
      (2, .translation 5 17),
      (1, .translation 21 21),
      (1, .light 34 34),
      (1, .translation 38 38),
      (2, .translation 30 43),
      (2, .translation 26 47),
      (2, .siteOffset 0),
      (1, .slack) ])
    (.dual 3 [
      (1, .translation 5 34),
      (1, .translation 17 38),
      (3, .translation 9 13),
      (2, .translation 5 17),
      (1, .translation 21 21),
      (1, .tail 34 34 [4, 4, 4, 4, 21]),
      (1, .translation 38 38),
      (3, .translation 30 43),
      (3, .translation 26 47),
      (3, .siteOffset 0),
      (3, .slack) ])

/-- The kernel check for support mask 149826782241329. -/
theorem widthTree51_3_149826782241329_ok : WidthTree.check 51 3 [0, 4, 5, 9, 13, 17, 21, 26, 30, 34, 38, 43, 47] widthTree51_3_149826782241329 = true := by
  decide +kernel

/-- The width split tree for support mask 321077024803105. -/
def widthTree51_3_321077024803105 : WidthTree :=
  .split 34 34 [5, 8, 8, 8, 8]
    (.dual 2 [
      (1, .sumAux),
      (2, .translation 31 42),
      (1, .translation 11 11),
      (2, .translation 8 14),
      (2, .translation 5 17),
      (1, .light 34 34),
      (2, .translation 28 45),
      (2, .translation 25 48),
      (2, .siteOffset 0),
      (1, .slack) ])
    (.split 0 48 [5, 5, 5, 42]
      (.dual 12 [
        (12, .sumAux),
        (12, .translation 31 42),
        (6, .translation 11 11),
        (6, .translation 5 34),
        (3, .translation 5 17),
        (12, .translation 14 25),
        (9, .siteOffset 17),
        (3, .tail 34 34 [5, 8, 8, 8, 8]),
        (1, .siteOffset 48),
        (12, .translation 28 45),
        (11, .light 0 48),
        (1, .siteOffset 0) ])
      (.dual 4 [
        (6, .tail 0 48 [5, 5, 5, 42]),
        (1, .translation 11 11),
        (4, .translation 14 25),
        (2, .translation 17 34),
        (2, .translation 28 28),
        (2, .translation 17 31),
        (2, .translation 11 31),
        (2, .translation 45 45),
        (1, .tail 34 34 [5, 8, 8, 8, 8]),
        (4, .sumAux) ]))

/-- The kernel check for support mask 321077024803105. -/
theorem widthTree51_3_321077024803105_ok : WidthTree.check 51 3 [0, 5, 8, 11, 14, 17, 25, 28, 31, 34, 42, 45, 48] widthTree51_3_321077024803105 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
