module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells32 : List Cell := [
  ⟨⟨3, 99⟩, ⟨97, 3199⟩, ⟨37, 83⟩, ⟨0, 0⟩, 16, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 14), ⟨1, 0⟩),
    (.pair 2 (.grid 0) (.grid 12) 0, ⟨1, 0⟩),
    (.pair 2 (.grid 2) (.grid 10) 0, ⟨1, 0⟩),
    (.pair 2 (.grid 4) (.grid 8) 0, ⟨1, 0⟩),
    (.pair 2 (.grid 6) (.grid 6) 0, ⟨1, 1⟩)]⟩,
  ⟨⟨97, 3199⟩, ⟨49, 1599⟩, ⟨739, 3199⟩, ⟨27, 3⟩, 15, 0, [
    (.shell, ⟨1, 0⟩),
    (.window 1 (.grid 13) (.grid 12), ⟨1, 1⟩),
    (.lev (.grid 12), ⟨1, 1⟩),
    (.pos (.grid 14), ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 12) 12, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 11) 12, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 10) 12, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 9) 12, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 8) 12, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 7) 12, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 6) 12, ⟨1, 1⟩)]⟩,
  ⟨⟨49, 1599⟩, ⟨1, 31⟩, ⟨739, 3199⟩, ⟨27, 3⟩, 15, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 12), ⟨1, 1⟩),
    (.pos (.grid 14), ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 12) 12, ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 13) 0, ⟨1, 1⟩),
    (.pair 1 (.grid 1) (.grid 11) 12, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 10) 12, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 9) 12, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 8) 12, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 7) 12, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 6) 12, ⟨1, 1⟩)]⟩,
  ⟨⟨1, 31⟩, ⟨13, 399⟩, ⟨37, 83⟩, ⟨0, 0⟩, 14, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 13), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 12) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 11) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 10) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 9) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 8) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 7) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 6) 10, ⟨1, 1⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells32_ok : cells32.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
