module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells25 : List Cell := [
  ⟨⟨73, 3999⟩, ⟨37, 1999⟩, ⟨727, 3199⟩, ⟨23, 1⟩, 24, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 22), ⟨1, 0⟩),
    (.pair 2 (.grid 0) (.grid 20) 7, ⟨1, 0⟩),
    (.pair 2 (.grid 2) (.grid 18) 7, ⟨1, 0⟩),
    (.pair 2 (.grid 4) (.grid 16) 7, ⟨1, 0⟩),
    (.pair 2 (.grid 6) (.grid 14) 7, ⟨1, 0⟩),
    (.pair 2 (.grid 8) (.grid 12) 7, ⟨1, 0⟩),
    (.pair 2 (.grid 10) (.grid 10) 7, ⟨1, 1⟩)]⟩,
  ⟨⟨37, 1999⟩, ⟨19, 999⟩, ⟨723, 3199⟩, ⟨23, 1⟩, 24, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 22), ⟨1, 0⟩),
    (.pair 2 (.grid 0) (.grid 20) 6, ⟨1, 0⟩),
    (.pair 2 (.grid 2) (.grid 18) 6, ⟨1, 0⟩),
    (.pair 2 (.grid 4) (.grid 16) 6, ⟨1, 0⟩),
    (.pair 2 (.grid 6) (.grid 14) 6, ⟨1, 0⟩),
    (.pair 2 (.grid 8) (.grid 12) 6, ⟨1, 0⟩),
    (.pair 2 (.grid 10) (.grid 10) 6, ⟨1, 1⟩)]⟩,
  ⟨⟨19, 999⟩, ⟨153, 7999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 24, 0, [
    (.shell, ⟨1, 0⟩),
    (.window 1 (.grid 22) (.grid 21), ⟨1, 3⟩),
    (.lev (.grid 19), ⟨1, 3⟩),
    (.pos (.grid 23), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 21) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 20) 7, ⟨3, 3⟩),
    (.pair 1 (.grid 1) (.grid 22) 0, ⟨1, 3⟩),
    (.pair 1 (.grid 2) (.grid 19) 7, ⟨3, 3⟩),
    (.pair 1 (.grid 2) (.grid 22) 0, ⟨1, 3⟩),
    (.pair 1 (.grid 3) (.grid 18) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 17) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 16) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 15) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 14) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 13) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 9) (.grid 12) 7, ⟨1, 0⟩),
    (.pair 1 (.grid 10) (.grid 11) 7, ⟨1, 0⟩)]⟩,
  ⟨⟨153, 7999⟩, ⟨77, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 23, 1, [
    (.shell, ⟨1, 0⟩),
    (.window 1 (.grid 0) (.top 0), ⟨1, 0⟩),
    (.pos (.grid 22), ⟨1, 0⟩),
    (.pair 1 (.top 0) (.grid 21) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 20) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 19) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 18) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 17) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 16) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 15) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 14) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 13) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 9) (.grid 12) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 10) (.grid 11) 6, ⟨1, 0⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells25_ok : cells25.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
