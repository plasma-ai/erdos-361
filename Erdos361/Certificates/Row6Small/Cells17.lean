module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells17 : List Cell := [
  ⟨⟨53, 3999⟩, ⟨27, 1999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 32, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 27), ⟨1, 4⟩),
    (.pos (.grid 32), ⟨4, 4⟩),
    (.pair 1 (.grid 0) (.grid 31) 5, ⟨1, 4⟩),
    (.pair 1 (.grid 2) (.grid 29) 5, ⟨1, 4⟩),
    (.pair 2 (.grid 0) (.grid 30) 5, ⟨3, 4⟩),
    (.pair 2 (.grid 2) (.grid 28) 5, ⟨1, 4⟩),
    (.pair 3 (.grid 1) (.grid 27) 5, ⟨1, 4⟩),
    (.pair 3 (.grid 11) (.grid 17) 5, ⟨1, 4⟩),
    (.pair 3 (.grid 12) (.grid 16) 5, ⟨3, 9⟩),
    (.pair 3 (.grid 14) (.grid 14) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 0) (.grid 27) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 2) (.grid 25) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 3) (.grid 24) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 4) (.grid 23) 5, ⟨3, 4⟩),
    (.pair 4 (.grid 6) (.grid 21) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 7) (.grid 20) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 8) (.grid 19) 5, ⟨3, 4⟩),
    (.pair 4 (.grid 10) (.grid 17) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 12) (.grid 15) 5, ⟨3, 9⟩)]⟩,
  ⟨⟨27, 1999⟩, ⟨109, 7999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 32, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 27), ⟨1, 4⟩),
    (.pos (.grid 32), ⟨4, 4⟩),
    (.pair 1 (.grid 0) (.grid 31) 5, ⟨4, 4⟩),
    (.pair 1 (.grid 1) (.grid 30) 5, ⟨3, 4⟩),
    (.pair 1 (.grid 2) (.grid 29) 5, ⟨2, 4⟩),
    (.pair 1 (.grid 3) (.grid 28) 5, ⟨1, 4⟩),
    (.pair 2 (.grid 1) (.grid 28) 5, ⟨1, 4⟩),
    (.pair 3 (.grid 0) (.grid 28) 5, ⟨1, 4⟩),
    (.pair 3 (.grid 3) (.grid 25) 5, ⟨1, 9⟩),
    (.pair 3 (.grid 6) (.grid 22) 5, ⟨3, 9⟩),
    (.pair 4 (.grid 2) (.grid 25) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 13) (.grid 14) 5, ⟨1, 1⟩),
    (.pair 5 (.grid 3) (.grid 23) 5, ⟨1, 1⟩),
    (.pair 5 (.grid 4) (.grid 22) 5, ⟨1, 4⟩),
    (.pair 5 (.grid 8) (.grid 18) 5, ⟨1, 1⟩),
    (.pair 5 (.grid 9) (.grid 17) 5, ⟨1, 1⟩)]⟩,
  ⟨⟨109, 7999⟩, ⟨11, 799⟩, ⟨37, 83⟩, ⟨0, 0⟩, 32, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 27), ⟨2, 4⟩),
    (.pos (.grid 32), ⟨3, 4⟩),
    (.pair 1 (.grid 0) (.grid 31) 5, ⟨3, 4⟩),
    (.pair 1 (.grid 1) (.grid 30) 5, ⟨2, 4⟩),
    (.pair 1 (.grid 2) (.grid 29) 5, ⟨1, 4⟩),
    (.pair 3 (.grid 0) (.grid 28) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 0) (.grid 26) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 1) (.grid 25) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 2) (.grid 24) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 3) (.grid 23) 5, ⟨2, 4⟩),
    (.pair 4 (.grid 4) (.grid 22) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 5) (.grid 21) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 6) (.grid 20) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 7) (.grid 19) 5, ⟨2, 4⟩),
    (.pair 4 (.grid 8) (.grid 18) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 9) (.grid 17) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 10) (.grid 16) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 11) (.grid 15) 5, ⟨2, 4⟩),
    (.pair 4 (.grid 12) (.grid 14) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 13) (.grid 13) 5, ⟨1, 9⟩)]⟩,
  ⟨⟨11, 799⟩, ⟨7, 499⟩, ⟨37, 83⟩, ⟨0, 0⟩, 31, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 26), ⟨1, 4⟩),
    (.pos (.grid 31), ⟨4, 4⟩),
    (.pair 1 (.grid 0) (.grid 30) 5, ⟨1, 4⟩),
    (.pair 1 (.grid 2) (.grid 28) 5, ⟨1, 4⟩),
    (.pair 2 (.grid 0) (.grid 29) 5, ⟨3, 4⟩),
    (.pair 2 (.grid 2) (.grid 27) 5, ⟨1, 4⟩),
    (.pair 3 (.grid 1) (.grid 26) 5, ⟨1, 4⟩),
    (.pair 3 (.grid 2) (.grid 25) 5, ⟨1, 4⟩),
    (.pair 3 (.grid 4) (.grid 23) 5, ⟨3, 4⟩),
    (.pair 3 (.grid 5) (.grid 22) 5, ⟨1, 4⟩),
    (.pair 3 (.grid 8) (.grid 19) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 0) (.grid 26) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 3) (.grid 23) 5, ⟨1, 4⟩),
    (.pair 4 (.grid 7) (.grid 19) 5, ⟨4, 4⟩),
    (.pair 4 (.grid 11) (.grid 15) 5, ⟨1, 0⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells17_ok : cells17.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
