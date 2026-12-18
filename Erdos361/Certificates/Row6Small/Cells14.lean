module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells14 : List Cell := [
  ⟨⟨9, 799⟩, ⟨91, 7999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 38, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 32), ⟨1, 5⟩),
    (.pos (.grid 38), ⟨5, 5⟩),
    (.pair 1 (.grid 0) (.grid 37) 3, ⟨1, 5⟩),
    (.pair 1 (.grid 2) (.grid 35) 3, ⟨1, 2⟩),
    (.pair 2 (.grid 0) (.grid 36) 3, ⟨2, 2⟩),
    (.pair 2 (.grid 2) (.grid 34) 3, ⟨1, 5⟩),
    (.pair 2 (.grid 3) (.grid 33) 3, ⟨1, 5⟩),
    (.pair 3 (.grid 1) (.grid 33) 3, ⟨1, 5⟩),
    (.pair 3 (.grid 3) (.grid 31) 3, ⟨1, 5⟩),
    (.pair 3 (.grid 5) (.grid 29) 3, ⟨1, 5⟩),
    (.pair 4 (.grid 0) (.grid 33) 3, ⟨1, 5⟩),
    (.pair 4 (.grid 2) (.grid 31) 3, ⟨1, 5⟩),
    (.pair 4 (.grid 8) (.grid 25) 3, ⟨1, 5⟩),
    (.pair 4 (.grid 12) (.grid 21) 3, ⟨1, 1⟩),
    (.pair 5 (.grid 10) (.grid 22) 3, ⟨1, 1⟩),
    (.pair 6 (.grid 4) (.grid 27) 3, ⟨1, 1⟩),
    (.pair 6 (.grid 6) (.grid 25) 3, ⟨1, 2⟩),
    (.pair 6 (.grid 15) (.grid 16) 3, ⟨1, 1⟩)]⟩,
  ⟨⟨91, 7999⟩, ⟨23, 1999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 38, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 32), ⟨1, 2⟩),
    (.pos (.grid 38), ⟨2, 2⟩),
    (.pair 1 (.grid 0) (.grid 37) 3, ⟨2, 2⟩),
    (.pair 1 (.grid 1) (.grid 36) 3, ⟨1, 2⟩),
    (.pair 3 (.grid 0) (.grid 34) 3, ⟨1, 2⟩),
    (.pair 3 (.grid 1) (.grid 33) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 2) (.grid 29) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 3) (.grid 28) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 4) (.grid 27) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 7) (.grid 24) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 8) (.grid 23) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 9) (.grid 22) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 12) (.grid 19) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 13) (.grid 18) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 14) (.grid 17) 3, ⟨1, 2⟩)]⟩,
  ⟨⟨23, 1999⟩, ⟨93, 7999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 38, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 31), ⟨2, 6⟩),
    (.pos (.grid 38), ⟨5, 6⟩),
    (.pair 1 (.grid 0) (.grid 37) 3, ⟨5, 6⟩),
    (.pair 1 (.grid 1) (.grid 36) 3, ⟨3, 6⟩),
    (.pair 1 (.grid 2) (.grid 35) 3, ⟨1, 6⟩),
    (.pair 1 (.grid 3) (.grid 34) 3, ⟨2, 6⟩),
    (.pair 1 (.grid 4) (.grid 33) 3, ⟨2, 6⟩),
    (.pair 2 (.grid 0) (.grid 35) 3, ⟨1, 6⟩),
    (.pair 2 (.grid 1) (.grid 34) 3, ⟨2, 6⟩),
    (.pair 3 (.grid 0) (.grid 34) 3, ⟨1, 6⟩),
    (.pair 4 (.grid 2) (.grid 30) 3, ⟨3, 6⟩),
    (.pair 4 (.grid 3) (.grid 29) 3, ⟨2, 6⟩),
    (.pair 4 (.grid 5) (.grid 27) 3, ⟨2, 6⟩),
    (.pair 4 (.grid 7) (.grid 25) 3, ⟨2, 6⟩),
    (.pair 4 (.grid 9) (.grid 23) 3, ⟨2, 6⟩),
    (.pair 4 (.grid 11) (.grid 21) 3, ⟨5, 13⟩),
    (.pair 5 (.grid 6) (.grid 25) 3, ⟨3, 6⟩),
    (.pair 5 (.grid 11) (.grid 20) 3, ⟨5, 13⟩),
    (.pair 5 (.grid 13) (.grid 18) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 15) (.grid 16) 3, ⟨5, 13⟩)]⟩,
  ⟨⟨93, 7999⟩, ⟨47, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 37, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 31), ⟨1, 5⟩),
    (.pos (.grid 37), ⟨5, 5⟩),
    (.pair 1 (.grid 0) (.grid 36) 3, ⟨1, 5⟩),
    (.pair 1 (.grid 2) (.grid 34) 3, ⟨1, 2⟩),
    (.pair 2 (.grid 0) (.grid 35) 3, ⟨2, 2⟩),
    (.pair 2 (.grid 2) (.grid 33) 3, ⟨1, 5⟩),
    (.pair 2 (.grid 3) (.grid 32) 3, ⟨1, 5⟩),
    (.pair 3 (.grid 0) (.grid 33) 3, ⟨1, 5⟩),
    (.pair 3 (.grid 6) (.grid 27) 3, ⟨1, 5⟩),
    (.pair 4 (.grid 5) (.grid 27) 3, ⟨1, 5⟩),
    (.pair 4 (.grid 13) (.grid 19) 3, ⟨1, 1⟩),
    (.pair 5 (.grid 1) (.grid 30) 3, ⟨1, 5⟩),
    (.pair 5 (.grid 3) (.grid 28) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 4) (.grid 27) 3, ⟨1, 5⟩),
    (.pair 5 (.grid 8) (.grid 23) 3, ⟨1, 1⟩),
    (.pair 5 (.grid 9) (.grid 22) 3, ⟨1, 1⟩),
    (.pair 5 (.grid 14) (.grid 17) 3, ⟨1, 1⟩),
    (.pair 6 (.grid 2) (.grid 28) 3, ⟨1, 5⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells14_ok : cells14.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
