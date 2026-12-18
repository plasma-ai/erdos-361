module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells33 : List Cell := [
  ⟨⟨13, 399⟩, ⟨27, 799⟩, ⟨741, 3199⟩, ⟨25, 3⟩, 14, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 11), ⟨1, 1⟩),
    (.pos (.grid 13), ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 11) 13, ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 12) 0, ⟨1, 1⟩),
    (.pair 1 (.grid 1) (.grid 10) 13, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 9) 13, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 8) 13, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 7) 13, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 6) 13, ⟨1, 0⟩)]⟩,
  ⟨⟨27, 799⟩, ⟨7, 199⟩, ⟨23, 99⟩, ⟨21, 3⟩, 12, 1, [
    (.mono (.top 1) (.grid 0), ⟨1, 0⟩),
    (.pos (.grid 11), ⟨1, 0⟩),
    (.pair 1 (.top 0) (.grid 10) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 9) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 8) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 7) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 6) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 5) 10, ⟨1, 0⟩)]⟩,
  ⟨⟨7, 199⟩, ⟨29, 799⟩, ⟨371, 1599⟩, ⟨23, 3⟩, 13, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 10), ⟨1, 1⟩),
    (.pos (.grid 12), ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 10) 14, ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 11) 0, ⟨1, 1⟩),
    (.pair 1 (.grid 1) (.grid 9) 14, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 8) 14, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 7) 14, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 6) 14, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 5) 14, ⟨1, 1⟩)]⟩,
  ⟨⟨29, 799⟩, ⟨3, 79⟩, ⟨733, 3199⟩, ⟨23, 3⟩, 12, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 11), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 10) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 9) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 8) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 7) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 6) 9, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 5) 9, ⟨1, 1⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells33_ok : cells33.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
