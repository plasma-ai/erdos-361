module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells15 : List Cell := [
  ⟨⟨47, 3999⟩, ⟨3, 249⟩, ⟨37, 83⟩, ⟨0, 0⟩, 37, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 31), ⟨1, 2⟩),
    (.pos (.grid 37), ⟨2, 2⟩),
    (.pair 1 (.grid 0) (.grid 36) 3, ⟨2, 2⟩),
    (.pair 1 (.grid 1) (.grid 35) 3, ⟨1, 2⟩),
    (.pair 2 (.grid 0) (.grid 34) 3, ⟨1, 2⟩),
    (.pair 2 (.grid 1) (.grid 33) 3, ⟨1, 2⟩),
    (.pair 2 (.grid 2) (.grid 32) 3, ⟨1, 2⟩),
    (.pair 4 (.grid 2) (.grid 29) 3, ⟨1, 2⟩),
    (.pair 4 (.grid 8) (.grid 23) 3, ⟨1, 2⟩),
    (.pair 4 (.grid 9) (.grid 22) 3, ⟨1, 2⟩),
    (.pair 4 (.grid 11) (.grid 20) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 3) (.grid 27) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 4) (.grid 26) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 6) (.grid 24) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 12) (.grid 18) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 13) (.grid 17) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 15) (.grid 15) 3, ⟨1, 5⟩)]⟩,
  ⟨⟨3, 249⟩, ⟨97, 7999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 36, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 30), ⟨1, 5⟩),
    (.pos (.grid 36), ⟨5, 5⟩),
    (.pair 1 (.grid 0) (.grid 35) 3, ⟨1, 5⟩),
    (.pair 1 (.grid 2) (.grid 33) 3, ⟨1, 5⟩),
    (.pair 1 (.grid 4) (.grid 31) 3, ⟨1, 5⟩),
    (.pair 2 (.grid 0) (.grid 34) 3, ⟨2, 2⟩),
    (.pair 2 (.grid 2) (.grid 32) 3, ⟨1, 2⟩),
    (.pair 3 (.grid 1) (.grid 31) 3, ⟨1, 5⟩),
    (.pair 3 (.grid 5) (.grid 27) 3, ⟨1, 5⟩),
    (.pair 3 (.grid 7) (.grid 25) 3, ⟨1, 5⟩),
    (.pair 4 (.grid 0) (.grid 31) 3, ⟨1, 5⟩),
    (.pair 5 (.grid 2) (.grid 28) 3, ⟨1, 5⟩),
    (.pair 5 (.grid 4) (.grid 26) 3, ⟨1, 5⟩),
    (.pair 5 (.grid 9) (.grid 21) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 14) (.grid 16) 3, ⟨1, 1⟩),
    (.pair 6 (.grid 3) (.grid 26) 3, ⟨1, 5⟩),
    (.pair 6 (.grid 4) (.grid 25) 3, ⟨1, 2⟩),
    (.pair 6 (.grid 8) (.grid 21) 3, ⟨1, 5⟩),
    (.pair 6 (.grid 10) (.grid 19) 3, ⟨1, 1⟩)]⟩,
  ⟨⟨97, 7999⟩, ⟨49, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 36, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 30), ⟨1, 2⟩),
    (.pos (.grid 36), ⟨2, 2⟩),
    (.pair 1 (.grid 0) (.grid 35) 4, ⟨2, 2⟩),
    (.pair 1 (.grid 1) (.grid 34) 4, ⟨1, 2⟩),
    (.pair 2 (.grid 0) (.grid 33) 4, ⟨1, 2⟩),
    (.pair 2 (.grid 1) (.grid 32) 4, ⟨1, 2⟩),
    (.pair 2 (.grid 2) (.grid 31) 4, ⟨1, 2⟩),
    (.pair 4 (.grid 3) (.grid 27) 4, ⟨1, 2⟩),
    (.pair 4 (.grid 4) (.grid 26) 4, ⟨1, 2⟩),
    (.pair 4 (.grid 8) (.grid 22) 4, ⟨1, 2⟩),
    (.pair 5 (.grid 2) (.grid 27) 4, ⟨1, 2⟩),
    (.pair 5 (.grid 7) (.grid 22) 4, ⟨2, 2⟩),
    (.pair 5 (.grid 12) (.grid 17) 4, ⟨1, 0⟩)]⟩,
  ⟨⟨49, 3999⟩, ⟨99, 7999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 35, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 29), ⟨1, 5⟩),
    (.pos (.grid 35), ⟨5, 5⟩),
    (.pair 1 (.grid 0) (.grid 34) 4, ⟨1, 1⟩),
    (.pair 2 (.grid 0) (.grid 33) 4, ⟨1, 2⟩),
    (.pair 2 (.grid 1) (.grid 32) 4, ⟨1, 2⟩),
    (.pair 2 (.grid 2) (.grid 31) 4, ⟨1, 5⟩),
    (.pair 2 (.grid 3) (.grid 30) 4, ⟨1, 5⟩),
    (.pair 3 (.grid 0) (.grid 31) 4, ⟨1, 5⟩),
    (.pair 3 (.grid 1) (.grid 30) 4, ⟨1, 5⟩),
    (.pair 3 (.grid 2) (.grid 29) 4, ⟨1, 5⟩),
    (.pair 3 (.grid 5) (.grid 26) 4, ⟨1, 2⟩),
    (.pair 4 (.grid 4) (.grid 26) 4, ⟨1, 2⟩),
    (.pair 4 (.grid 8) (.grid 22) 4, ⟨1, 0⟩),
    (.pair 5 (.grid 3) (.grid 26) 4, ⟨1, 2⟩),
    (.pair 5 (.grid 12) (.grid 17) 4, ⟨1, 0⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells15_ok : cells15.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
