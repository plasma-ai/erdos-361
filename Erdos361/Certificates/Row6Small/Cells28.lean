module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells28 : List Cell := [
  ⟨⟨343, 15999⟩, ⟨43, 1999⟩, ⟨73, 319⟩, ⟨39, 3⟩, 21, 0, [
    (.shell, ⟨1, 0⟩),
    (.window 1 (.grid 19) (.grid 18), ⟨1, 2⟩),
    (.lev (.grid 17), ⟨1, 2⟩),
    (.pos (.grid 20), ⟨2, 2⟩),
    (.pair 1 (.grid 0) (.grid 18) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 17) 8, ⟨2, 2⟩),
    (.pair 1 (.grid 1) (.grid 19) 0, ⟨1, 2⟩),
    (.pair 1 (.grid 2) (.grid 16) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 15) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 14) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 13) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 12) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 11) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 10) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 9) (.grid 9) 8, ⟨1, 1⟩)]⟩,
  ⟨⟨43, 1999⟩, ⟨11, 499⟩, ⟨73, 319⟩, ⟨39, 3⟩, 21, 0, [
    (.shell, ⟨1, 0⟩),
    (.window 1 (.grid 18) (.grid 17), ⟨1, 2⟩),
    (.lev (.grid 17), ⟨1, 2⟩),
    (.pos (.grid 20), ⟨2, 2⟩),
    (.pair 1 (.grid 0) (.grid 18) 8, ⟨1, 2⟩),
    (.pair 1 (.grid 0) (.grid 19) 0, ⟨2, 2⟩),
    (.pair 1 (.grid 1) (.grid 17) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 16) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 15) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 14) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 13) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 12) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 11) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 10) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 9) (.grid 9) 8, ⟨1, 1⟩)]⟩,
  ⟨⟨11, 499⟩, ⟨23, 999⟩, ⟨1, 3⟩, ⟨17, 1⟩, 20, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 18), ⟨1, 0⟩),
    (.pair 2 (.grid 0) (.grid 16) 8, ⟨1, 0⟩),
    (.pair 2 (.grid 2) (.grid 14) 8, ⟨1, 0⟩),
    (.pair 2 (.grid 4) (.grid 12) 8, ⟨1, 0⟩),
    (.pair 2 (.grid 6) (.grid 10) 8, ⟨1, 0⟩),
    (.pair 2 (.grid 8) (.grid 8) 8, ⟨1, 1⟩)]⟩,
  ⟨⟨23, 999⟩, ⟨47, 1999⟩, ⟨723, 3199⟩, ⟨37, 3⟩, 19, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 18), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 17) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 16) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 15) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 14) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 13) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 12) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 11) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 10) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 9) 6, ⟨1, 0⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells28_ok : cells28.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
