module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells30 : List Cell := [
  ⟨⟨1, 39⟩, ⟨13, 499⟩, ⟨1, 3⟩, ⟨15, 1⟩, 18, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 16), ⟨1, 0⟩),
    (.pair 2 (.grid 0) (.grid 14) 4, ⟨1, 0⟩),
    (.pair 2 (.grid 2) (.grid 12) 4, ⟨1, 0⟩),
    (.pair 2 (.grid 4) (.grid 10) 4, ⟨1, 0⟩),
    (.pair 2 (.grid 6) (.grid 8) 4, ⟨1, 0⟩)]⟩,
  ⟨⟨13, 499⟩, ⟨53, 1999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 17, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 16), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 15) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 14) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 13) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 12) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 11) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 10) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 9) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 8) 7, ⟨1, 0⟩)]⟩,
  ⟨⟨53, 1999⟩, ⟨27, 999⟩, ⟨23, 99⟩, ⟨31, 3⟩, 17, 0, [
    (.shell, ⟨1, 0⟩),
    (.window 1 (.grid 15) (.grid 14), ⟨1, 1⟩),
    (.lev (.grid 14), ⟨1, 1⟩),
    (.pos (.grid 16), ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 14) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 13) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 12) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 11) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 10) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 9) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 8) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 7) 10, ⟨1, 1⟩)]⟩,
  ⟨⟨27, 999⟩, ⟨11, 399⟩, ⟨23, 99⟩, ⟨31, 3⟩, 17, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 14), ⟨1, 1⟩),
    (.pos (.grid 16), ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 14) 10, ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 15) 0, ⟨1, 1⟩),
    (.pair 1 (.grid 1) (.grid 13) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 12) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 11) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 10) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 9) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 8) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 7) 10, ⟨1, 1⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells30_ok : cells30.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
