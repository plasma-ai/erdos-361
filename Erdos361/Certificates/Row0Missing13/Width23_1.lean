module

public import Erdos361.Certificates.Row0Missing13.WidthChecker

/-! # Width certificates at order 23 and target 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- The width split tree for support mask 82565. -/
def widthTree23_1_82565 : WidthTree :=
  .split 0 0 [0, 2, 2, 2, 2, 16]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 9 9),
      (6, .translation 7 14),
      (6, .translation 2 16),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 12 [
      (4, .tail 0 0 [0, 2, 2, 2, 2, 16]),
      (3, .translation 9 9),
      (12, .translation 7 14),
      (6, .translation 9 16),
      (2, .translation 2 16),
      (12, .sumAux) ])

/-- The kernel check for support mask 82565. -/
theorem widthTree23_1_82565_ok : WidthTree.check 23 1 [0, 2, 7, 9, 14, 16] widthTree23_1_82565 = true := by
  decide +kernel

/-- The width split tree for support mask 287249. -/
def widthTree23_1_287249 : WidthTree :=
  .split 0 0 [0, 14, 14, 14, 14, 14]
    (.dual 6 [
      (2, .light 0 0),
      (6, .sumAux),
      (6, .translation 9 13),
      (3, .translation 14 14),
      (6, .translation 4 18),
      (2, .siteOffset 0) ])
    (.dual 5 [
      (3, .sumAux),
      (5, .translation 9 13),
      (1, .tail 0 0 [0, 14, 14, 14, 14, 14]),
      (5, .translation 4 18),
      (2, .siteOffset 0),
      (2, .slack) ])

/-- The kernel check for support mask 287249. -/
theorem widthTree23_1_287249_ok : WidthTree.check 23 1 [0, 4, 9, 13, 14, 18] widthTree23_1_287249 = true := by
  decide +kernel

/-- The width split tree for support mask 304161. -/
def widthTree23_1_304161 : WidthTree :=
  .split 0 0 [0, 13, 13, 13, 13, 18]
    (.dual 6 [
      (2, .light 0 0),
      (6, .sumAux),
      (3, .translation 10 10),
      (6, .translation 5 15),
      (6, .translation 13 18),
      (2, .siteOffset 0) ])
    (.dual 6 [
      (6, .sumAux),
      (3, .translation 10 10),
      (2, .tail 0 0 [0, 13, 13, 13, 13, 18]),
      (6, .translation 5 15),
      (2, .translation 18 18) ])

/-- The kernel check for support mask 304161. -/
theorem widthTree23_1_304161_ok : WidthTree.check 23 1 [0, 5, 10, 13, 15, 18] widthTree23_1_304161 = true := by
  decide +kernel

/-- The width split tree for support mask 559249. -/
def widthTree23_1_559249 : WidthTree :=
  .split 0 0 [0, 7, 7, 7, 7, 19]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 4 4),
      (6, .translation 11 15),
      (6, .translation 7 19),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 30 [
      (8, .translation 7 19),
      (15, .translation 4 4),
      (10, .tail 0 0 [0, 7, 7, 7, 7, 19]),
      (6, .translation 15 15),
      (18, .translation 11 15),
      (12, .translation 11 19),
      (30, .sumAux) ])

/-- The kernel check for support mask 559249. -/
theorem widthTree23_1_559249_ok : WidthTree.check 23 1 [0, 4, 7, 11, 15, 19] widthTree23_1_559249 = true := by
  decide +kernel

/-- The width split tree for support mask 6295041. -/
def widthTree23_1_6295041 : WidthTree :=
  .split 0 0 [0, 9, 9, 9, 9, 11]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 10 10),
      (6, .translation 9 11),
      (6, .translation 21 22),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 3 [
      (1, .translation 9 11),
      (1, .tail 0 0 [0, 9, 9, 9, 9, 11]),
      (1, .translation 10 10),
      (2, .translation 21 22),
      (1, .translation 10 22),
      (1, .translation 11 21),
      (3, .sumAux) ])

/-- The kernel check for support mask 6295041. -/
theorem widthTree23_1_6295041_ok : WidthTree.check 23 1 [0, 9, 10, 11, 21, 22] widthTree23_1_6295041 = true := by
  decide +kernel

/-- The width split tree for support mask 8126465. -/
def widthTree23_1_8126465 : WidthTree :=
  .split 0 0 [0, 18, 18, 18, 18, 21]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 20 20),
      (6, .translation 19 21),
      (6, .translation 18 22),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.split 22 22 [18, 18, 18, 18]
      (.dual 24 [
        (24, .sumAux),
        (6, .tail 0 0 [0, 18, 18, 18, 18, 21]),
        (3, .translation 19 19),
        (12, .translation 20 20),
        (18, .translation 19 21),
        (10, .light 22 22),
        (6, .siteOffset 0),
        (4, .siteOffset 22) ])
      (.dual 6 [
        (6, .sumAux),
        (2, .tail 0 0 [0, 18, 18, 18, 18, 21]),
        (2, .translation 20 21),
        (2, .translation 20 20),
        (2, .translation 19 21),
        (4, .translation 19 22),
        (1, .tail 22 22 [18, 18, 18, 18]) ]))

/-- The kernel check for support mask 8126465. -/
theorem widthTree23_1_8126465_ok : WidthTree.check 23 1 [0, 18, 19, 20, 21, 22] widthTree23_1_8126465 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
