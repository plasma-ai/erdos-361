module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells24 : List Cell := [
  ⟨⟨281, 15999⟩, ⟨141, 7999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 25, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 24), ⟨1, 0⟩),
    (.pair 2 (.grid 0) (.grid 22) 7, ⟨1, 0⟩),
    (.pair 3 (.grid 2) (.grid 19) 7, ⟨1, 0⟩),
    (.pair 3 (.grid 9) (.grid 12) 7, ⟨1, 0⟩),
    (.pair 4 (.grid 5) (.grid 15) 7, ⟨1, 0⟩)]⟩,
  ⟨⟨141, 7999⟩, ⟨71, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 24, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 24), ⟨1, 0⟩),
    (.pair 2 (.grid 0) (.grid 22) 7, ⟨1, 0⟩),
    (.pair 2 (.grid 9) (.grid 13) 7, ⟨1, 1⟩),
    (.pair 3 (.grid 6) (.grid 15) 7, ⟨1, 1⟩),
    (.pair 3 (.grid 10) (.grid 11) 7, ⟨1, 1⟩),
    (.pair 4 (.grid 2) (.grid 18) 7, ⟨1, 0⟩),
    (.pair 4 (.grid 6) (.grid 14) 7, ⟨1, 1⟩)]⟩,
  ⟨⟨71, 3999⟩, ⟨9, 499⟩, ⟨37, 83⟩, ⟨0, 0⟩, 24, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 21), ⟨1, 2⟩),
    (.pos (.grid 24), ⟨2, 2⟩),
    (.pair 1 (.grid 0) (.grid 23) 7, ⟨1, 2⟩),
    (.pair 2 (.grid 0) (.grid 22) 7, ⟨1, 2⟩),
    (.pair 3 (.grid 0) (.grid 20) 7, ⟨1, 2⟩),
    (.pair 3 (.grid 1) (.grid 19) 7, ⟨1, 2⟩),
    (.pair 3 (.grid 2) (.grid 18) 7, ⟨1, 2⟩),
    (.pair 3 (.grid 3) (.grid 17) 7, ⟨1, 2⟩),
    (.pair 3 (.grid 4) (.grid 16) 7, ⟨1, 2⟩),
    (.pair 3 (.grid 5) (.grid 15) 7, ⟨1, 2⟩),
    (.pair 3 (.grid 6) (.grid 14) 7, ⟨1, 2⟩),
    (.pair 3 (.grid 7) (.grid 13) 7, ⟨1, 2⟩),
    (.pair 3 (.grid 8) (.grid 12) 7, ⟨1, 2⟩),
    (.pair 3 (.grid 9) (.grid 11) 7, ⟨1, 2⟩),
    (.pair 3 (.grid 10) (.grid 10) 7, ⟨1, 5⟩)]⟩,
  ⟨⟨9, 499⟩, ⟨73, 3999⟩, ⟨727, 3199⟩, ⟨47, 3⟩, 25, 0, [
    (.shell, ⟨1, 0⟩),
    (.window 1 (.grid 23) (.grid 22), ⟨1, 3⟩),
    (.lev (.grid 20), ⟨1, 3⟩),
    (.pos (.grid 24), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 22) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 21) 7, ⟨3, 3⟩),
    (.pair 1 (.grid 1) (.grid 23) 0, ⟨1, 3⟩),
    (.pair 1 (.grid 2) (.grid 20) 7, ⟨3, 3⟩),
    (.pair 1 (.grid 2) (.grid 23) 0, ⟨1, 3⟩),
    (.pair 1 (.grid 3) (.grid 19) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 18) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 17) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 16) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 15) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 14) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 9) (.grid 13) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 10) (.grid 12) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 11) (.grid 11) 7, ⟨1, 1⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells24_ok : cells24.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
