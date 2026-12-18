module

public import Erdos361.Certificates.Row24Phase.Cover
public import Erdos361.Certificates.Row24Phase.B1Data01

/-! # Band B1 of the row 24 signed-phase cells

The 11 cells of band B1 with their trapezoids, all checked, and the cover of the band
by its trapezoids.

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row24Phase

/-- The cells of band B1 with their trapezoids. -/
def bandB1 : List (Cell × List Piece) := [
  (cellB1_0, cellB1_0_pieces), (cellB1_1, cellB1_1_pieces), (cellB1_2, cellB1_2_pieces),
  (cellB1_3, cellB1_3_pieces), (cellB1_4, cellB1_4_pieces), (cellB1_5, cellB1_5_pieces),
  (cellB1_6, cellB1_6_pieces), (cellB1_7, cellB1_7_pieces), (cellB1_8, cellB1_8_pieces),
  (cellB1_9, cellB1_9_pieces), (cellB1_10, cellB1_10_pieces)]

/-- Every cell and trapezoid of band B1 passes. -/
theorem bandB1_ok : bandB1.all (fun cp => cp.1.headOK && cp.2.all cp.1.pieceOK) = true := by
  simp only [bandB1, List.all_cons, List.all_nil,
    cellB1_0_head, cellB1_0_pieces_ok, cellB1_1_head, cellB1_1_pieces_ok,
    cellB1_2_head, cellB1_2_pieces_ok, cellB1_3_head, cellB1_3_pieces_ok,
    cellB1_4_head, cellB1_4_pieces_ok, cellB1_5_head, cellB1_5_pieces_ok,
    cellB1_6_head, cellB1_6_pieces_ok, cellB1_7_head, cellB1_7_pieces_ok,
    cellB1_8_head, cellB1_8_pieces_ok, cellB1_9_head, cellB1_9_pieces_ok,
    cellB1_10_head, cellB1_10_pieces_ok, Bool.and_self]

/-- The lower line of band B1. -/
def loB1 : Line := ⟨-4, 20, 55⟩

/-- The upper line of band B1. -/
def hiB1 : Line := ⟨4, 2, 55⟩

set_option maxRecDepth 4096 in
/-- The heights of band B1 above the first. -/
def heightsB1 : List (ℕ × ℕ) := [
  (191, 438), (69, 158), (211, 483), (7, 16), (81, 185), (251, 573), (101, 230), (109, 248),
  (359, 816), (11, 25), (609, 1384), (125, 284), (391, 888), (689, 1564), (141, 320), (769, 1744),
  (15, 34), (551, 1248), (631, 1428), (221, 500), (237, 536), (301, 680), (381, 860), (4, 9)]

set_option maxRecDepth 4096 in
/-- The chains of slabs 0 to 23 of band B1, as (cell, trapezoid) indices. -/
def slabsB1_0 : List (List (ℕ × ℕ)) := [
  [(6, 0), (5, 0), (5, 1), (5, 2), (5, 3), (4, 0), (4, 1), (4, 2), (0, 0), (0, 1), (1, 0),
   (2, 0), (2, 1), (2, 2), (3, 0)],
  [(6, 0), (5, 4), (5, 5), (5, 6), (5, 7), (4, 0), (4, 1), (4, 2), (0, 0), (0, 1), (1, 0),
   (2, 0), (2, 1), (2, 2), (3, 0)],
  [(6, 0), (5, 4), (5, 5), (5, 6), (5, 7), (4, 0), (4, 1), (4, 2), (0, 0), (0, 1), (1, 0), (2, 3)],
  [(6, 0), (5, 8), (5, 9), (5, 10), (4, 3), (4, 4), (4, 5), (4, 6), (0, 0), (0, 1), (1, 0),
   (2, 3)],
  [(5, 11), (5, 12), (5, 13), (4, 7), (4, 8), (4, 9), (4, 10), (0, 0), (0, 1), (1, 0), (2, 3)],
  [(5, 14), (4, 7), (4, 8), (4, 9), (4, 10), (0, 0), (0, 1), (1, 0), (2, 3)],
  [(5, 14), (4, 11), (4, 12), (4, 13), (4, 14), (0, 0), (0, 1), (1, 0), (2, 3)],
  [(4, 15), (4, 16), (4, 17), (4, 18), (0, 0), (0, 1), (1, 0), (2, 3)],
  [(4, 15), (4, 16), (4, 17), (4, 18), (0, 0), (0, 1), (1, 0), (2, 4), (2, 5), (7, 0)],
  [(4, 15), (4, 16), (4, 17), (4, 18), (0, 0), (0, 1), (1, 1), (1, 2), (2, 6), (7, 0)],
  [(4, 19), (4, 20), (4, 21), (0, 0), (0, 1), (1, 1), (1, 2), (2, 6), (7, 0)],
  [(4, 19), (4, 20), (4, 21), (0, 2), (0, 3), (1, 3), (1, 4), (2, 6), (7, 0)],
  [(4, 22), (4, 23), (4, 24), (4, 25), (0, 4), (1, 3), (1, 4), (2, 6), (7, 0)],
  [(4, 26), (4, 27), (4, 28), (4, 29), (0, 4), (1, 3), (1, 4), (2, 6), (7, 0)],
  [(4, 26), (4, 27), (4, 28), (4, 29), (0, 4), (1, 5), (2, 7), (2, 8), (7, 0)],
  [(4, 30), (4, 31), (0, 4), (1, 5), (2, 7), (2, 8), (7, 0)],
  [(4, 30), (4, 31), (0, 4), (1, 5), (2, 9), (7, 1), (7, 2)],
  [(4, 32), (4, 33), (8, 0), (10, 0), (9, 0), (7, 3), (7, 4)],
  [(4, 34), (8, 1), (8, 2), (10, 0), (9, 0), (7, 3), (7, 4)],
  [(4, 34), (8, 3), (10, 1), (10, 2), (9, 0), (7, 3), (7, 4)],
  [(8, 4), (10, 1), (10, 2), (9, 0), (7, 3), (7, 4)],
  [(8, 4), (10, 3), (9, 1), (9, 2), (7, 3), (7, 4)],
  [(10, 4), (9, 1), (9, 2), (7, 3), (7, 4)],
  [(9, 3), (9, 4), (7, 3), (7, 4)]]

/-- The chain of every slab of band B1. -/
def slabsB1 : List (List (ℕ × ℕ)) :=
  slabsB1_0

/-- Band B1 is covered by its trapezoids from `61/140` to `4/9`. -/
theorem coverB1_ok : coverOK bandB1 loB1 hiB1 (61, 140) (4, 9) heightsB1 slabsB1 = true := by
  decide +kernel

end Erdos361.Certificates.Row24Phase
