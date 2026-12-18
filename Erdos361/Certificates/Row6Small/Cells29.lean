module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells29 : List Cell := [
  ⟨⟨47, 1999⟩, ⟨19, 799⟩, ⟨711, 3199⟩, ⟨37, 3⟩, 19, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 18), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 17) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 16) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 15) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 14) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 13) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 12) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 11) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 10) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 9) 0, ⟨1, 0⟩)]⟩,
  ⟨⟨19, 799⟩, ⟨3, 124⟩, ⟨733, 3199⟩, ⟨35, 3⟩, 19, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 15), ⟨1, 2⟩),
    (.pos (.grid 18), ⟨2, 2⟩),
    (.pair 1 (.grid 0) (.grid 16) 9, ⟨1, 2⟩),
    (.pair 1 (.grid 0) (.grid 17) 0, ⟨2, 2⟩),
    (.pair 1 (.grid 1) (.grid 15) 9, ⟨2, 2⟩),
    (.pair 1 (.grid 1) (.grid 16) 0, ⟨1, 2⟩),
    (.pair 1 (.grid 2) (.grid 14) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 13) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 12) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 11) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 10) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 9) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 8) 9, ⟨1, 1⟩)]⟩,
  ⟨⟨3, 124⟩, ⟨49, 1999⟩, ⟨733, 3199⟩, ⟨35, 3⟩, 19, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 15), ⟨1, 2⟩),
    (.pos (.grid 18), ⟨2, 2⟩),
    (.pair 1 (.grid 0) (.grid 16) 9, ⟨2, 2⟩),
    (.pair 1 (.grid 0) (.grid 17) 0, ⟨1, 2⟩),
    (.pair 1 (.grid 1) (.grid 15) 9, ⟨2, 2⟩),
    (.pair 1 (.grid 1) (.grid 17) 0, ⟨1, 2⟩),
    (.pair 1 (.grid 2) (.grid 14) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 13) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 12) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 11) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 10) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 9) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 8) 9, ⟨1, 1⟩)]⟩,
  ⟨⟨49, 1999⟩, ⟨1, 39⟩, ⟨1, 3⟩, ⟨31, 3⟩, 18, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 17), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 16) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 15) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 14) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 13) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 12) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 11) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 10) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 9) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 8) 6, ⟨1, 1⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells29_ok : cells29.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
