module

public import Erdos361.Certificates.Row0Missing13.WidthChecker

/-! # Width certificates at order 31 and target 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- The width split tree for support mask 84431009. -/
def widthTree31_1_84431009 : WidthTree :=
  .split 0 0 [0, 5, 5, 5, 5, 12]
    (.dual 6 [
      (2, .light 0 0),
      (6, .translation 14 19),
      (6, .translation 5 12),
      (3, .translation 24 24),
      (6, .translation 7 26),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 12 [
      (5, .translation 24 24),
      (4, .tail 0 0 [0, 5, 5, 5, 5, 12]),
      (12, .translation 14 19),
      (2, .translation 12 12),
      (4, .translation 12 24),
      (12, .translation 7 26),
      (12, .sumAux) ])

/-- The kernel check for support mask 84431009. -/
theorem widthTree31_1_84431009_ok : WidthTree.check 31 1 [0, 5, 7, 12, 14, 19, 24, 26] widthTree31_1_84431009 = true := by
  decide +kernel

/-- The width split tree for support mask 151143561. -/
def widthTree31_1_151143561 : WidthTree :=
  .split 0 0 [3, 3, 3, 3, 24, 27]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 10 10),
      (6, .translation 7 14),
      (6, .translation 3 17),
      (6, .sumAux),
      (6, .translation 24 27),
      (2, .siteOffset 0) ])
    (.dual 8 [
      (6, .sumAux),
      (3, .tail 0 0 [3, 3, 3, 3, 24, 27]),
      (4, .translation 10 10),
      (8, .translation 7 14),
      (4, .translation 17 17),
      (5, .translation 24 27),
      (2, .siteOffset 0),
      (2, .slack) ])

/-- The kernel check for support mask 151143561. -/
theorem widthTree31_1_151143561_ok : WidthTree.check 31 1 [0, 3, 7, 10, 14, 17, 24, 27] widthTree31_1_151143561 = true := by
  decide +kernel

/-- The width split tree for support mask 302027337. -/
def widthTree31_1_302027337 : WidthTree :=
  .split 0 0 [0, 25, 25, 25, 25, 25]
    (.dual 6 [
      (2, .light 0 0),
      (2, .siteOffset 0),
      (6, .sumAux),
      (3, .translation 9 9),
      (6, .translation 6 12),
      (6, .translation 3 15),
      (6, .translation 25 28) ])
    (.dual 10 [
      (5, .translation 9 9),
      (9, .sumAux),
      (10, .translation 6 12),
      (10, .translation 3 15),
      (3, .tail 0 0 [0, 25, 25, 25, 25, 25]),
      (5, .translation 28 28),
      (1, .siteOffset 0),
      (1, .slack) ])

/-- The kernel check for support mask 302027337. -/
theorem widthTree31_1_302027337_ok : WidthTree.check 31 1 [0, 3, 6, 9, 12, 15, 25, 28] widthTree31_1_302027337 = true := by
  decide +kernel

/-- The width split tree for support mask 542124549. -/
def widthTree31_1_542124549 : WidthTree :=
  .split 0 0 [2, 2, 2, 2, 11, 13]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 9 9),
      (6, .translation 11 13),
      (6, .sumAux),
      (6, .translation 2 22),
      (6, .translation 20 29),
      (2, .siteOffset 0) ])
    (.dual 8 [
      (6, .sumAux),
      (3, .tail 0 0 [2, 2, 2, 2, 11, 13]),
      (4, .translation 9 9),
      (4, .translation 13 22),
      (1, .translation 11 13),
      (8, .translation 20 29),
      (4, .translation 11 22),
      (2, .siteOffset 0),
      (2, .slack) ])

/-- The kernel check for support mask 542124549. -/
theorem widthTree31_1_542124549_ok : WidthTree.check 31 1 [0, 2, 9, 11, 13, 20, 22, 29] widthTree31_1_542124549 = true := by
  decide +kernel

/-- The width split tree for support mask 1124339809. -/
def widthTree31_1_1124339809 : WidthTree :=
  .split 0 0 [0, 25, 25, 25, 25, 25]
    (.dual 6 [
      (2, .light 0 0),
      (6, .translation 12 30),
      (6, .translation 5 6),
      (2, .siteOffset 0),
      (6, .translation 18 24),
      (3, .translation 25 25),
      (6, .sumAux) ])
    (.dual 5 [
      (3, .sumAux),
      (5, .translation 12 30),
      (5, .translation 5 6),
      (5, .translation 18 24),
      (1, .tail 0 0 [0, 25, 25, 25, 25, 25]),
      (2, .siteOffset 0),
      (2, .slack) ])

/-- The kernel check for support mask 1124339809. -/
theorem widthTree31_1_1124339809_ok : WidthTree.check 31 1 [0, 5, 6, 12, 18, 24, 25, 30] widthTree31_1_1124339809 = true := by
  decide +kernel

/-- The width split tree for support mask 1175487521. -/
def widthTree31_1_1175487521 : WidthTree :=
  .split 0 0 [26, 26, 26, 26, 26, 26]
    (.dual 6 [
      (2, .light 0 0),
      (6, .sumAux),
      (2, .siteOffset 0),
      (6, .translation 15 20),
      (6, .translation 10 25),
      (3, .translation 26 26),
      (6, .translation 5 30) ])
    (.dual 6 [
      (2, .sumAux),
      (6, .translation 15 20),
      (6, .translation 10 25),
      (1, .tail 0 0 [26, 26, 26, 26, 26, 26]),
      (6, .translation 5 30),
      (4, .siteOffset 0),
      (4, .slack) ])

/-- The kernel check for support mask 1175487521. -/
theorem widthTree31_1_1175487521_ok : WidthTree.check 31 1 [0, 5, 10, 15, 20, 25, 26, 30] widthTree31_1_1175487521 = true := by
  decide +kernel

/-- The width split tree for support mask 1879109633. -/
def widthTree31_1_1879109633 : WidthTree :=
  .split 0 0 [0, 12, 12, 12, 12, 15]
    (.dual 6 [
      (2, .light 0 0),
      (6, .translation 13 14),
      (6, .translation 12 15),
      (3, .translation 29 29),
      (6, .translation 28 30),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 24 [
      (7, .translation 12 15),
      (8, .tail 0 0 [0, 12, 12, 12, 12, 15]),
      (3, .translation 14 14),
      (18, .translation 13 14),
      (18, .translation 28 30),
      (6, .translation 13 30),
      (12, .translation 29 29),
      (9, .translation 15 28),
      (24, .sumAux) ])

/-- The kernel check for support mask 1879109633. -/
theorem widthTree31_1_1879109633_ok : WidthTree.check 31 1 [0, 12, 13, 14, 15, 28, 29, 30] widthTree31_1_1879109633 = true := by
  decide +kernel

/-- The width split tree for support mask 2130706433. -/
def widthTree31_1_2130706433 : WidthTree :=
  .split 0 0 [0, 24, 24, 24, 24, 29]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 27 27),
      (6, .translation 26 28),
      (6, .translation 25 29),
      (6, .translation 24 30),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 12 [
      (6, .translation 30 30),
      (4, .tail 0 0 [0, 24, 24, 24, 24, 29]),
      (2, .translation 26 29),
      (2, .translation 27 28),
      (5, .translation 27 27),
      (10, .translation 26 28),
      (12, .translation 25 29),
      (12, .sumAux) ])

/-- The kernel check for support mask 2130706433. -/
theorem widthTree31_1_2130706433_ok : WidthTree.check 31 1 [0, 24, 25, 26, 27, 28, 29, 30] widthTree31_1_2130706433 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
