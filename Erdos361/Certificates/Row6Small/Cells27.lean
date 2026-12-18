module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells27 : List Cell := [
  ⟨⟨17, 799⟩, ⟨171, 7999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 21, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 20), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 19) 1, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 18) 1, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 17) 1, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 16) 1, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 15) 1, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 14) 1, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 13) 1, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 12) 1, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 11) 1, ⟨1, 0⟩),
    (.pair 1 (.grid 9) (.grid 10) 1, ⟨1, 0⟩)]⟩,
  ⟨⟨171, 7999⟩, ⟨137, 6399⟩, ⟨717, 3199⟩, ⟨37, 3⟩, 20, 1, [
    (.mono (.top 1) (.grid 0), ⟨1, 0⟩),
    (.pos (.grid 19), ⟨1, 0⟩),
    (.pair 1 (.top 0) (.grid 18) 1, ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 17) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 16) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 15) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 14) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 13) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 12) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 11) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 10) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 9) 3, ⟨1, 0⟩)]⟩,
  ⟨⟨137, 6399⟩, ⟨1371, 63999⟩, ⟨717, 3199⟩, ⟨37, 3⟩, 20, 1, [
    (.mono (.top 1) (.grid 0), ⟨1, 0⟩),
    (.pos (.grid 19), ⟨1, 0⟩),
    (.pair 1 (.top 0) (.grid 18) 1, ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 17) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 16) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 15) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 14) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 13) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 12) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 11) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 10) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 8) (.grid 9) 3, ⟨1, 0⟩)]⟩,
  ⟨⟨1371, 63999⟩, ⟨343, 15999⟩, ⟨73, 319⟩, ⟨39, 3⟩, 21, 0, [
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
    (.pair 1 (.grid 9) (.grid 9) 8, ⟨1, 1⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells27_ok : cells27.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
