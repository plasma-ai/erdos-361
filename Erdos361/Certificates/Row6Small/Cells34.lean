module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells34 : List Cell := [
  ⟨⟨3, 79⟩, ⟨31, 799⟩, ⟨37, 83⟩, ⟨0, 0⟩, 12, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 11), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 10) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 9) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 8) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 7) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 6) 4, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 5) 4, ⟨1, 1⟩)]⟩,
  ⟨⟨31, 799⟩, ⟨1, 24⟩, ⟨1, 3⟩, ⟨19, 3⟩, 12, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 9), ⟨1, 1⟩),
    (.pos (.grid 11), ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 9) 11, ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 10) 0, ⟨1, 1⟩),
    (.pair 1 (.grid 1) (.grid 8) 11, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 7) 11, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 6) 11, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 5) 11, ⟨1, 0⟩)]⟩,
  ⟨⟨1, 24⟩, ⟨33, 799⟩, ⟨1, 3⟩, ⟨19, 3⟩, 11, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 10), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 9) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 8) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 7) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 6) 10, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 5) 10, ⟨1, 0⟩)]⟩,
  ⟨⟨33, 799⟩, ⟨1, 23⟩, ⟨37, 83⟩, ⟨0, 0⟩, 11, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 10), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 9) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 8) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 7) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 6) 3, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 5) 3, ⟨1, 0⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells34_ok : cells34.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
