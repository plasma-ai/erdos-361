module

public import Erdos361.Certificates.Row0Missing13.WidthChecker

/-! # Width certificates at order 19 and target 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- The width split tree for support mask 34961. -/
def widthTree19_1_34961 : WidthTree :=
  .split 0 0 [0, 4, 4, 4, 4, 4]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 4 4),
      (3, .translation 11 11),
      (6, .translation 7 15),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 10 [
      (6, .sumAux),
      (2, .tail 0 0 [0, 4, 4, 4, 4, 4]),
      (5, .translation 11 11),
      (10, .translation 7 15),
      (4, .siteOffset 0),
      (4, .slack) ])

/-- The kernel check for support mask 34961. -/
theorem widthTree19_1_34961_ok : WidthTree.check 19 1 [0, 4, 7, 11, 15] widthTree19_1_34961 = true := by
  decide +kernel

/-- The width split tree for support mask 66121. -/
def widthTree19_1_66121 : WidthTree :=
  .split 0 0 [16, 16, 16, 16, 16, 16]
    (.dual 6 [
      (2, .light 0 0),
      (6, .sumAux),
      (3, .translation 6 6),
      (6, .translation 3 9),
      (3, .translation 16 16),
      (2, .siteOffset 0) ])
    (.split 0 0 [3, 3, 6, 9, 9, 9]
      (.dual 18 [
        (4, .light 0 0),
        (18, .sumAux),
        (9, .translation 6 6),
        (18, .translation 3 9),
        (3, .tail 0 0 [16, 16, 16, 16, 16, 16]),
        (4, .siteOffset 0) ])
      (.dual 12 [
        (5, .translation 6 6),
        (2, .translation 3 3),
        (4, .tail 0 0 [3, 3, 6, 9, 9, 9]),
        (2, .tail 0 0 [16, 16, 16, 16, 16, 16]),
        (12, .sumAux) ]))

/-- The kernel check for support mask 66121. -/
theorem widthTree19_1_66121_ok : WidthTree.check 19 1 [0, 3, 6, 9, 16] widthTree19_1_66121 = true := by
  decide +kernel

/-- The width split tree for support mask 163861. -/
def widthTree19_1_163861 : WidthTree :=
  .split 0 0 [0, 15, 15, 15, 15, 17]
    (.dual 3 [
      (1, .light 0 0),
      (3, .sumAux),
      (3, .translation 2 4),
      (3, .translation 15 17),
      (1, .siteOffset 0) ])
    (.dual 3 [
      (3, .sumAux),
      (3, .translation 2 4),
      (1, .tail 0 0 [0, 15, 15, 15, 15, 17]),
      (1, .translation 17 17) ])

/-- The kernel check for support mask 163861. -/
theorem widthTree19_1_163861_ok : WidthTree.check 19 1 [0, 2, 4, 15, 17] widthTree19_1_163861 = true := by
  decide +kernel

/-- The width split tree for support mask 393985. -/
def widthTree19_1_393985 : WidthTree :=
  .split 0 0 [8, 8, 8, 8, 9, 17]
    (.dual 3 [
      (1, .light 0 0),
      (3, .sumAux),
      (3, .translation 9 17),
      (3, .translation 8 18),
      (1, .siteOffset 0) ])
    (.split 0 0 [0, 9, 17, 17, 17, 17]
      (.dual 3 [
        (1, .light 0 0),
        (3, .translation 9 17),
        (3, .translation 8 18),
        (3, .sumAux),
        (1, .siteOffset 0) ])
      (.dual 12 [
        (6, .translation 8 18),
        (3, .tail 0 0 [8, 8, 8, 8, 9, 17]),
        (2, .tail 0 0 [0, 9, 17, 17, 17, 17]),
        (1, .translation 9 17),
        (6, .translation 9 18),
        (12, .sumAux) ]))

/-- The kernel check for support mask 393985. -/
theorem widthTree19_1_393985_ok : WidthTree.check 19 1 [0, 8, 9, 17, 18] widthTree19_1_393985 = true := by
  decide +kernel

/-- The width split tree for support mask 491521. -/
def widthTree19_1_491521 : WidthTree :=
  .split 0 0 [0, 15, 15, 15, 15, 17]
    (.dual 3 [
      (1, .light 0 0),
      (3, .translation 16 17),
      (3, .translation 15 18),
      (1, .siteOffset 0),
      (3, .sumAux) ])
    (.split 18 18 [15, 15, 15, 15]
      (.dual 24 [
        (24, .sumAux),
        (6, .tail 0 0 [0, 15, 15, 15, 15, 17]),
        (3, .translation 16 16),
        (18, .translation 16 17),
        (10, .light 18 18),
        (6, .siteOffset 0),
        (4, .siteOffset 18) ])
      (.dual 21 [
        (21, .sumAux),
        (7, .tail 0 0 [0, 15, 15, 15, 15, 17]),
        (4, .translation 17 17),
        (6, .translation 16 17),
        (15, .translation 16 18),
        (3, .tail 18 18 [15, 15, 15, 15]) ]))

/-- The kernel check for support mask 491521. -/
theorem widthTree19_1_491521_ok : WidthTree.check 19 1 [0, 15, 16, 17, 18] widthTree19_1_491521 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
