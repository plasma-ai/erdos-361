module

public import Erdos361.Certificates.Row24Phase.BandBx
public import Erdos361.Certificates.Row24Phase.BandBT

/-! # The Bx and BT signed-phase covers of row 24

The Bx triangle has two affine upper sides. Indices refer to the existing
band data. The chains use the endpoint inequalities of the Row24Phase cover checker.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24Phase

/-- The lower line of BxLeft. -/
def loBxLeft : Line := ⟨2, 0, 25⟩

/-- The upper line of BxLeft. -/
def hiBxLeft : Line := ⟨-7, 24, 44⟩

/-- The heights of BxLeft above the first. -/
def heightsBxLeft : List (ℕ × ℕ) := [
  (93, 212), (101, 230), (214, 487), (109, 248)]

set_option maxRecDepth 4096 in
/-- The chains of slabs 0 to 3 of band BxLeft, as (cell, trapezoid) indices. -/
def slabsBxLeft_0 : List (List (ℕ × ℕ)) := [
  [(0, 0), (0, 1)],
  [(0, 2), (0, 3), (1, 0), (1, 1)],
  [(0, 4), (0, 5), (0, 6), (1, 0), (1, 1)],
  [(0, 7), (1, 2), (1, 3), (1, 4), (1, 5)]]

/-- The chain of every slab of band BxLeft. -/
def slabsBxLeft : List (List (ℕ × ℕ)) :=
  slabsBxLeft_0

/-- The trapezoids cover BxLeft. -/
theorem coverBxLeft_ok : coverOK bandBx loBxLeft hiBxLeft
    (263, 600) (109, 248) heightsBxLeft slabsBxLeft = true := by
  decide +kernel

/-- The lower line of BxRight. -/
def loBxRight : Line := ⟨2, 0, 25⟩

/-- The upper line of BxRight. -/
def hiBxRight : Line := ⟨15, -20, 77⟩

/-- The heights of BxRight above the first. -/
def heightsBxRight : List (ℕ × ℕ) := [
  (117, 266), (11, 25), (137, 311), (141, 320), (145, 329), (1035, 2348), (463, 1050),
  (1091, 2474), (157, 356), (793, 1798), (15, 34), (551, 1248), (193, 437), (221, 500)]

set_option maxRecDepth 4096 in
/-- The chains of slabs 0 to 13 of band BxRight, as (cell, trapezoid) indices. -/
def slabsBxRight_0 : List (List (ℕ × ℕ)) := [
  [(0, 7), (1, 6), (1, 7), (1, 8), (1, 9)],
  [(0, 7), (1, 10), (1, 11), (1, 12), (1, 13)],
  [(2, 0), (2, 1), (2, 2), (1, 14), (1, 15), (1, 16), (1, 17)],
  [(2, 0), (2, 1), (2, 2), (1, 18), (1, 19), (1, 20)],
  [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (1, 18), (1, 19), (1, 20)],
  [(2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (1, 18), (1, 19), (1, 20)],
  [(2, 13), (2, 14), (2, 15), (2, 16), (2, 17), (1, 18), (1, 19), (1, 20)],
  [(2, 18), (2, 19), (2, 20), (2, 21), (2, 22), (2, 23), (2, 24), (1, 18), (1, 19), (1, 20)],
  [(2, 25), (2, 26), (2, 27), (2, 28), (2, 29), (2, 30), (2, 31), (1, 18), (1, 19), (1, 20)],
  [(2, 32), (2, 33), (2, 34), (2, 35), (2, 36), (2, 37), (2, 38), (1, 18), (1, 19), (1, 20)],
  [(2, 39), (2, 40), (2, 41), (2, 42), (2, 43), (2, 44), (2, 45), (1, 18), (1, 19), (1, 20)],
  [(2, 46), (2, 47), (2, 48), (2, 49), (2, 50)],
  [(2, 51), (2, 52), (2, 53), (2, 54)],
  [(2, 55)]]

/-- The chain of every slab of band BxRight. -/
def slabsBxRight : List (List (ℕ × ℕ)) :=
  slabsBxRight_0

/-- The trapezoids cover BxRight. -/
theorem coverBxRight_ok : coverOK bandBx loBxRight hiBxRight
    (109, 248) (221, 500) heightsBxRight slabsBxRight = true := by
  decide +kernel

/-- The lower line of BT. -/
def loBT : Line := ⟨27, 0, 250⟩

/-- The upper line of BT. -/
def hiBT : Line := ⟨-7, 24, 33⟩

/-- The heights of BT above the first. -/
def heightsBT : List (ℕ × ℕ) := [
  (37, 84), (221, 500), (23, 52), (177, 400), (147, 332), (2547, 5750), (39, 88), (4, 9)]

set_option maxRecDepth 4096 in
/-- The chains of slabs 0 to 7 of band BT, as (cell, trapezoid) indices. -/
def slabsBT_0 : List (List (ℕ × ℕ)) := [
  [(1, 0)],
  [(1, 1), (0, 0)],
  [(1, 2), (1, 3), (0, 0)],
  [(1, 4), (0, 0)],
  [(2, 0), (1, 5), (0, 0)],
  [(2, 1), (0, 0)],
  [(2, 2), (2, 3), (0, 0)],
  [(2, 4), (0, 0)]]

/-- The chain of every slab of band BT. -/
def slabsBT : List (List (ℕ × ℕ)) :=
  slabsBT_0

/-- The trapezoids cover BT. -/
theorem coverBT_ok : coverOK bandBT loBT hiBT
    (2641, 6000) (4, 9) heightsBT slabsBT = true := by
  decide +kernel

end Erdos361.Certificates.Row24Phase
