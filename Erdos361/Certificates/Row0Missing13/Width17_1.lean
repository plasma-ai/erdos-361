module

public import Erdos361.Certificates.Row0Missing13.WidthChecker

/-! # Width certificates at order 17 and target 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- The width split tree for support mask 29. -/
def widthTree17_1_29 : WidthTree :=
  .split 0 0 [0, 2, 4, 4, 4, 4]
    (.dual 6 [
      (2, .light 0 0),
      (6, .sumAux),
      (6, .translation 2 4),
      (3, .translation 3 3),
      (2, .siteOffset 0) ])
    (.dual 8 [
      (6, .sumAux),
      (1, .translation 3 3),
      (6, .translation 2 3),
      (2, .tail 0 0 [0, 2, 4, 4, 4, 4]),
      (2, .siteOffset 0),
      (2, .slack) ])

/-- The kernel check for support mask 29. -/
theorem widthTree17_1_29_ok : WidthTree.check 17 1 [0, 2, 3, 4] widthTree17_1_29 = true := by
  decide +kernel

/-- The width split tree for support mask 1161. -/
def widthTree17_1_1161 : WidthTree :=
  .split 0 0 [0, 7, 7, 7, 7, 7]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 7 7),
      (6, .translation 3 10),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 5 [
      (3, .sumAux),
      (1, .tail 0 0 [0, 7, 7, 7, 7, 7]),
      (5, .translation 3 10),
      (2, .siteOffset 0),
      (2, .slack) ])

/-- The kernel check for support mask 1161. -/
theorem widthTree17_1_1161_ok : WidthTree.check 17 1 [0, 3, 7, 10] widthTree17_1_1161 = true := by
  decide +kernel

/-- The width split tree for support mask 4257. -/
def widthTree17_1_4257 : WidthTree :=
  .split 0 0 [0, 7, 7, 7, 7, 7]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 5 5),
      (6, .translation 7 12),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 10 [
      (9, .sumAux),
      (5, .translation 5 5),
      (3, .tail 0 0 [0, 7, 7, 7, 7, 7]),
      (5, .translation 12 12),
      (1, .siteOffset 0),
      (1, .slack) ])

/-- The kernel check for support mask 4257. -/
theorem widthTree17_1_4257_ok : WidthTree.check 17 1 [0, 5, 7, 12] widthTree17_1_4257 = true := by
  decide +kernel

/-- The width split tree for support mask 4369. -/
def widthTree17_1_4369 : WidthTree :=
  .split 0 0 [4, 4, 8, 12, 12, 12]
    (.dual 6 [
      (2, .light 0 0),
      (6, .sumAux),
      (3, .translation 8 8),
      (6, .translation 4 12),
      (2, .siteOffset 0) ])
    (.dual 5 [
      (4, .sumAux),
      (2, .tail 0 0 [4, 4, 8, 12, 12, 12]),
      (1, .translation 4 8),
      (1, .translation 8 8),
      (1, .siteOffset 0),
      (1, .slack) ])

/-- The kernel check for support mask 4369. -/
theorem widthTree17_1_4369_ok : WidthTree.check 17 1 [0, 4, 8, 12] widthTree17_1_4369 = true := by
  decide +kernel

/-- The width split tree for support mask 5249. -/
def widthTree17_1_5249 : WidthTree :=
  .split 0 0 [0, 7, 7, 7, 7, 7]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 7 7),
      (6, .translation 10 12),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 5 [
      (3, .sumAux),
      (1, .tail 0 0 [0, 7, 7, 7, 7, 7]),
      (5, .translation 10 12),
      (2, .siteOffset 0),
      (2, .slack) ])

/-- The kernel check for support mask 5249. -/
theorem widthTree17_1_5249_ok : WidthTree.check 17 1 [0, 7, 10, 12] widthTree17_1_5249 = true := by
  decide +kernel

/-- The width split tree for support mask 16649. -/
def widthTree17_1_16649 : WidthTree :=
  .split 0 0 [0, 3, 8, 8, 8, 8]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 3 3),
      (3, .translation 8 8),
      (3, .translation 14 14),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 8 [
      (6, .sumAux),
      (3, .translation 3 3),
      (2, .tail 0 0 [0, 3, 8, 8, 8, 8]),
      (4, .translation 14 14),
      (2, .siteOffset 0),
      (2, .slack) ])

/-- The kernel check for support mask 16649. -/
theorem widthTree17_1_16649_ok : WidthTree.check 17 1 [0, 3, 8, 14] widthTree17_1_16649 = true := by
  decide +kernel

/-- The width split tree for support mask 18441. -/
def widthTree17_1_18441 : WidthTree :=
  .split 0 0 [3, 3, 3, 3, 3, 3]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 3 3),
      (6, .translation 11 14),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 6 [
      (2, .sumAux),
      (1, .tail 0 0 [3, 3, 3, 3, 3, 3]),
      (6, .translation 11 14),
      (4, .siteOffset 0),
      (4, .slack) ])

/-- The kernel check for support mask 18441. -/
theorem widthTree17_1_18441_ok : WidthTree.check 17 1 [0, 3, 11, 14] widthTree17_1_18441 = true := by
  decide +kernel

/-- The width split tree for support mask 32789. -/
def widthTree17_1_32789 : WidthTree :=
  .split 0 0 [2, 2, 2, 4, 4, 4]
    (.dual 6 [
      (2, .light 0 0),
      (6, .sumAux),
      (6, .translation 2 4),
      (3, .translation 15 15),
      (2, .siteOffset 0) ])
    (.dual 6 [
      (4, .sumAux),
      (2, .tail 0 0 [2, 2, 2, 4, 4, 4]),
      (3, .translation 15 15),
      (2, .siteOffset 0),
      (2, .slack) ])

/-- The kernel check for support mask 32789. -/
theorem widthTree17_1_32789_ok : WidthTree.check 17 1 [0, 2, 4, 15] widthTree17_1_32789 = true := by
  decide +kernel

/-- The width split tree for support mask 65921. -/
def widthTree17_1_65921 : WidthTree :=
  .split 0 0 [0, 7, 7, 7, 7, 7]
    (.dual 6 [
      (2, .light 0 0),
      (6, .translation 7 8),
      (3, .translation 16 16),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 12 [
      (12, .sumAux),
      (4, .tail 0 0 [0, 7, 7, 7, 7, 7]),
      (2, .translation 8 8),
      (8, .translation 8 16),
      (3, .translation 16 16) ])

/-- The kernel check for support mask 65921. -/
theorem widthTree17_1_65921_ok : WidthTree.check 17 1 [0, 7, 8, 16] widthTree17_1_65921 = true := by
  decide +kernel

/-- The width split tree for support mask 67617. -/
def widthTree17_1_67617 : WidthTree :=
  .split 0 0 [11, 11, 16, 16, 16, 16]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 5 5),
      (6, .sumAux),
      (6, .translation 11 16),
      (2, .siteOffset 0) ])
    (.dual 3 [
      (2, .sumAux),
      (1, .translation 5 5),
      (1, .translation 5 11),
      (1, .tail 0 0 [11, 11, 16, 16, 16, 16]),
      (1, .siteOffset 0),
      (1, .slack) ])

/-- The kernel check for support mask 67617. -/
theorem widthTree17_1_67617_ok : WidthTree.check 17 1 [0, 5, 11, 16] widthTree17_1_67617 = true := by
  decide +kernel

/-- The width split tree for support mask 98561. -/
def widthTree17_1_98561 : WidthTree :=
  .split 0 0 [0, 8, 15, 15, 15, 16]
    (.dual 6 [
      (2, .light 0 0),
      (6, .sumAux),
      (6, .translation 8 16),
      (3, .translation 15 15),
      (2, .siteOffset 0) ])
    (.dual 3 [
      (3, .sumAux),
      (1, .tail 0 0 [0, 8, 15, 15, 15, 16]),
      (2, .translation 8 16) ])

/-- The kernel check for support mask 98561. -/
theorem widthTree17_1_98561_ok : WidthTree.check 17 1 [0, 8, 15, 16] widthTree17_1_98561 = true := by
  decide +kernel

/-- The width split tree for support mask 114689. -/
def widthTree17_1_114689 : WidthTree :=
  .split 0 0 [14, 14, 14, 14, 14, 16]
    (.dual 6 [
      (2, .light 0 0),
      (3, .translation 15 15),
      (6, .translation 14 16),
      (2, .siteOffset 0),
      (6, .sumAux) ])
    (.dual 6 [
      (4, .sumAux),
      (2, .tail 0 0 [14, 14, 14, 14, 14, 16]),
      (1, .translation 15 15),
      (4, .translation 15 16),
      (2, .siteOffset 0),
      (2, .slack) ])

/-- The kernel check for support mask 114689. -/
theorem widthTree17_1_114689_ok : WidthTree.check 17 1 [0, 14, 15, 16] widthTree17_1_114689 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
