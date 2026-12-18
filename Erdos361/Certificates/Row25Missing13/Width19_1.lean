module

public import Erdos361.Certificates.Row25Missing13.WidthChecker

/-! # Width certificates at order 19 and target 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- The width split tree for support mask 34961. -/
def widthTree19_1_34961 : WidthTree :=
  .split 0 0 [4, 4, 4, 4, 4]
    (.dual 78 [
      (26, .light 0 0),
      (39, .translation 4 4),
      (39, .translation 11 11),
      (78, .translation 7 15),
      (26, .siteOffset 0),
      (78, .sumAux),
      (134, .shift) ])
    (.dual 130 [
      (115, .shift),
      (26, .tail 0 0 [4, 4, 4, 4, 4]),
      (65, .translation 11 11),
      (130, .translation 7 15),
      (78, .siteOffset 0),
      (78, .slack),
      (52, .sumAux) ])

/-- The kernel check for support mask 34961. -/
theorem widthTree19_1_34961_ok : WidthTree.check 19 1 [0, 4, 7, 11, 15] widthTree19_1_34961 = true := by
  decide +kernel

/-- The width split tree for support mask 66121. -/
def widthTree19_1_66121 : WidthTree :=
  .split 0 0 [3, 9, 9, 9, 9]
    (.dual 78 [
      (26, .light 0 0),
      (134, .shift),
      (39, .translation 6 6),
      (78, .translation 3 9),
      (39, .translation 16 16),
      (26, .siteOffset 0),
      (78, .sumAux) ])
    (.dual 130 [
      (104, .sumAux),
      (26, .translation 6 6),
      (78, .translation 3 6),
      (52, .tail 0 0 [3, 9, 9, 9, 9]),
      (65, .translation 16 16),
      (26, .siteOffset 0),
      (26, .slack),
      (11, .shift) ])

/-- The kernel check for support mask 66121. -/
theorem widthTree19_1_66121_ok : WidthTree.check 19 1 [0, 3, 6, 9, 16] widthTree19_1_66121 = true := by
  decide +kernel

/-- The width split tree for support mask 163861. -/
def widthTree19_1_163861 : WidthTree :=
  .split 0 0 [15, 15, 15, 15, 17]
    (.dual 39 [
      (13, .light 0 0),
      (39, .translation 2 4),
      (39, .translation 15 17),
      (13, .siteOffset 0),
      (39, .sumAux),
      (67, .shift) ])
    (.dual 39 [
      (26, .sumAux),
      (39, .translation 2 4),
      (13, .tail 0 0 [15, 15, 15, 15, 17]),
      (13, .translation 17 17),
      (13, .siteOffset 0),
      (13, .slack),
      (15, .shift) ])

/-- The kernel check for support mask 163861. -/
theorem widthTree19_1_163861_ok : WidthTree.check 19 1 [0, 2, 4, 15, 17] widthTree19_1_163861 = true := by
  decide +kernel

/-- The width split tree for support mask 393985. -/
def widthTree19_1_393985 : WidthTree :=
  .split 0 0 [8, 8, 8, 17, 17]
    (.dual 39 [
      (13, .light 0 0),
      (67, .shift),
      (39, .translation 9 17),
      (39, .translation 8 18),
      (13, .siteOffset 0),
      (39, .sumAux) ])
    (.dual 10 [
      (3, .translation 8 18),
      (5, .tail 0 0 [8, 8, 8, 17, 17]),
      (1, .translation 9 9),
      (8, .translation 9 18),
      (10, .sumAux) ])

/-- The kernel check for support mask 393985. -/
theorem widthTree19_1_393985_ok : WidthTree.check 19 1 [0, 8, 9, 17, 18] widthTree19_1_393985 = true := by
  decide +kernel

/-- The width split tree for support mask 491521. -/
def widthTree19_1_491521 : WidthTree :=
  .split 0 0 [15, 15, 15, 15, 17]
    (.dual 39 [
      (13, .light 0 0),
      (39, .translation 16 17),
      (39, .translation 15 18),
      (13, .siteOffset 0),
      (39, .sumAux),
      (67, .shift) ])
    (.dual 10 [
      (10, .sumAux),
      (5, .tail 0 0 [15, 15, 15, 15, 17]),
      (2, .translation 17 17),
      (2, .translation 16 17),
      (8, .translation 16 18),
      (1, .translation 18 18) ])

/-- The kernel check for support mask 491521. -/
theorem widthTree19_1_491521_ok : WidthTree.check 19 1 [0, 15, 16, 17, 18] widthTree19_1_491521 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
