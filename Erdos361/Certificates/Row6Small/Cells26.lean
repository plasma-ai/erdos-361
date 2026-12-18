module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells26 : List Cell := [
  ⟨⟨77, 3999⟩, ⟨39, 1999⟩, ⟨1, 3⟩, ⟨39, 3⟩, 24, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 21), ⟨1, 0⟩),
    (.pair 3 (.grid 0) (.grid 18) 0, ⟨1, 0⟩),
    (.pair 3 (.grid 3) (.grid 15) 0, ⟨1, 0⟩),
    (.pair 3 (.grid 6) (.grid 12) 0, ⟨1, 0⟩),
    (.pair 3 (.grid 9) (.grid 9) 0, ⟨1, 1⟩)]⟩,
  ⟨⟨39, 1999⟩, ⟨1, 49⟩, ⟨1, 3⟩, ⟨39, 3⟩, 24, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 21), ⟨1, 0⟩),
    (.pair 3 (.grid 0) (.grid 18) 0, ⟨1, 0⟩),
    (.pair 3 (.grid 3) (.grid 15) 0, ⟨1, 0⟩),
    (.pair 3 (.grid 6) (.grid 12) 0, ⟨1, 0⟩),
    (.pair 3 (.grid 9) (.grid 9) 0, ⟨1, 1⟩)]⟩,
  ⟨⟨1, 49⟩, ⟨21, 999⟩, ⟨727, 3199⟩, ⟨21, 1⟩, 22, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 20), ⟨1, 0⟩),
    (.pair 2 (.grid 0) (.grid 18) 7, ⟨1, 0⟩),
    (.pair 2 (.grid 2) (.grid 16) 7, ⟨1, 0⟩),
    (.pair 2 (.grid 4) (.grid 14) 7, ⟨1, 0⟩),
    (.pair 2 (.grid 6) (.grid 12) 7, ⟨1, 0⟩),
    (.pair 2 (.grid 8) (.grid 10) 7, ⟨1, 0⟩)]⟩,
  ⟨⟨21, 999⟩, ⟨17, 799⟩, ⟨9, 39⟩, ⟨41, 3⟩, 21, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 20), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 19) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 18) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 17) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 16) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 15) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 14) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 13) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 12) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 11) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 9) (.grid 10) 4, ⟨1, 0⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells26_ok : cells26.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
