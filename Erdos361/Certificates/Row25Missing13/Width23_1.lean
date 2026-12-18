module

public import Erdos361.Certificates.Row25Missing13.WidthChecker

/-! # Width certificates at order 23 and target 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- The width split tree for support mask 82565. -/
def widthTree23_1_82565 : WidthTree :=
  .split 0 0 [2, 2, 2, 2, 16]
    (.dual 78 [
      (26, .light 0 0),
      (39, .translation 9 9),
      (78, .translation 7 14),
      (78, .translation 2 16),
      (26, .siteOffset 0),
      (78, .sumAux),
      (167, .shift) ])
    (.dual 65 [
      (52, .sumAux),
      (26, .tail 0 0 [2, 2, 2, 2, 16]),
      (13, .translation 9 9),
      (65, .translation 7 14),
      (39, .translation 9 16),
      (13, .siteOffset 0),
      (13, .slack),
      (33, .shift) ])

/-- The kernel check for support mask 82565. -/
theorem widthTree23_1_82565_ok : WidthTree.check 23 1 [0, 2, 7, 9, 14, 16] widthTree23_1_82565 = true := by
  decide +kernel

/-- The width split tree for support mask 287249. -/
def widthTree23_1_287249 : WidthTree :=
  .split 0 0 [14, 14, 14, 14, 14]
    (.dual 78 [
      (26, .light 0 0),
      (167, .shift),
      (78, .translation 9 13),
      (39, .translation 14 14),
      (78, .translation 4 18),
      (26, .siteOffset 0),
      (78, .sumAux) ])
    (.dual 65 [
      (85, .shift),
      (65, .translation 9 13),
      (13, .tail 0 0 [14, 14, 14, 14, 14]),
      (65, .translation 4 18),
      (39, .siteOffset 0),
      (39, .slack),
      (26, .sumAux) ])

/-- The kernel check for support mask 287249. -/
theorem widthTree23_1_287249_ok : WidthTree.check 23 1 [0, 4, 9, 13, 14, 18] widthTree23_1_287249 = true := by
  decide +kernel

/-- The width split tree for support mask 304161. -/
def widthTree23_1_304161 : WidthTree :=
  .split 0 0 [13, 13, 13, 13, 18]
    (.dual 78 [
      (26, .light 0 0),
      (167, .shift),
      (39, .translation 10 10),
      (78, .translation 5 15),
      (78, .translation 13 18),
      (26, .siteOffset 0),
      (78, .sumAux) ])
    (.dual 78 [
      (52, .sumAux),
      (39, .translation 10 10),
      (26, .tail 0 0 [13, 13, 13, 13, 18]),
      (78, .translation 5 15),
      (26, .translation 18 18),
      (26, .siteOffset 0),
      (26, .slack),
      (63, .shift) ])

/-- The kernel check for support mask 304161. -/
theorem widthTree23_1_304161_ok : WidthTree.check 23 1 [0, 5, 10, 13, 15, 18] widthTree23_1_304161 = true := by
  decide +kernel

/-- The width split tree for support mask 559249. -/
def widthTree23_1_559249 : WidthTree :=
  .split 0 0 [7, 7, 7, 7, 19]
    (.dual 78 [
      (26, .light 0 0),
      (39, .translation 4 4),
      (78, .translation 11 15),
      (78, .translation 7 19),
      (26, .siteOffset 0),
      (78, .sumAux),
      (167, .shift) ])
    (.dual 286 [
      (260, .sumAux),
      (143, .translation 4 4),
      (130, .tail 0 0 [7, 7, 7, 7, 19]),
      (78, .translation 15 15),
      (130, .translation 11 15),
      (156, .translation 11 19),
      (26, .siteOffset 0),
      (26, .slack),
      (75, .shift) ])

/-- The kernel check for support mask 559249. -/
theorem widthTree23_1_559249_ok : WidthTree.check 23 1 [0, 4, 7, 11, 15, 19] widthTree23_1_559249 = true := by
  decide +kernel

/-- The width split tree for support mask 6295041. -/
def widthTree23_1_6295041 : WidthTree :=
  .split 0 0 [9, 9, 9, 9, 11]
    (.dual 78 [
      (26, .light 0 0),
      (78, .translation 21 22),
      (39, .translation 10 10),
      (78, .translation 9 11),
      (26, .siteOffset 0),
      (78, .sumAux),
      (167, .shift) ])
    (.dual 52 [
      (52, .sumAux),
      (26, .tail 0 0 [9, 9, 9, 9, 11]),
      (13, .translation 10 10),
      (26, .translation 21 22),
      (26, .translation 11 21),
      (26, .translation 10 22),
      (3, .shift) ])

/-- The kernel check for support mask 6295041. -/
theorem widthTree23_1_6295041_ok : WidthTree.check 23 1 [0, 9, 10, 11, 21, 22] widthTree23_1_6295041 = true := by
  decide +kernel

/-- The width split tree for support mask 8126465. -/
def widthTree23_1_8126465 : WidthTree :=
  .split 0 0 [18, 18, 18, 18, 21]
    (.dual 78 [
      (26, .light 0 0),
      (39, .translation 20 20),
      (78, .translation 19 21),
      (78, .translation 18 22),
      (26, .siteOffset 0),
      (78, .sumAux),
      (167, .shift) ])
    (.dual 6 [
      (6, .sumAux),
      (3, .tail 0 0 [18, 18, 18, 18, 21]),
      (1, .translation 20 21),
      (3, .translation 20 20),
      (1, .translation 19 21),
      (5, .translation 19 22),
      (1, .translation 21 22) ])

/-- The kernel check for support mask 8126465. -/
theorem widthTree23_1_8126465_ok : WidthTree.check 23 1 [0, 18, 19, 20, 21, 22] widthTree23_1_8126465 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
