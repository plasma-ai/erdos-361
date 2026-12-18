module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells23 : List Cell := [
  ⟨⟨271, 15999⟩, ⟨17, 999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 25, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 21), ⟨1, 3⟩),
    (.pos (.grid 25), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 24) 6, ⟨1, 3⟩),
    (.pair 1 (.grid 2) (.grid 22) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 0) (.grid 23) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 0) (.grid 21) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 1) (.grid 20) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 2) (.grid 19) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 3) (.grid 18) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 4) (.grid 17) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 5) (.grid 16) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 6) (.grid 15) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 7) (.grid 14) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 8) (.grid 13) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 9) (.grid 12) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 10) (.grid 11) 6, ⟨1, 3⟩)]⟩,
  ⟨⟨17, 999⟩, ⟨69, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 25, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 21), ⟨1, 3⟩),
    (.pos (.grid 25), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 24) 6, ⟨1, 3⟩),
    (.pair 1 (.grid 2) (.grid 22) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 0) (.grid 23) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 0) (.grid 21) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 1) (.grid 20) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 2) (.grid 19) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 3) (.grid 18) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 4) (.grid 17) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 5) (.grid 16) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 6) (.grid 15) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 7) (.grid 14) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 8) (.grid 13) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 9) (.grid 12) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 10) (.grid 11) 6, ⟨1, 3⟩)]⟩,
  ⟨⟨69, 3999⟩, ⟨7, 399⟩, ⟨37, 83⟩, ⟨0, 0⟩, 25, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 21), ⟨1, 3⟩),
    (.pos (.grid 25), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 24) 6, ⟨3, 3⟩),
    (.pair 1 (.grid 1) (.grid 23) 6, ⟨1, 1⟩),
    (.pair 1 (.grid 2) (.grid 22) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 1) (.grid 21) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 3) (.grid 19) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 8) (.grid 14) 6, ⟨1, 1⟩),
    (.pair 2 (.grid 9) (.grid 13) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 0) (.grid 21) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 2) (.grid 19) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 3) (.grid 18) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 5) (.grid 16) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 6) (.grid 15) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 10) (.grid 11) 6, ⟨1, 1⟩)]⟩,
  ⟨⟨7, 399⟩, ⟨281, 15999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 25, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 24), ⟨1, 0⟩),
    (.pair 2 (.grid 0) (.grid 22) 7, ⟨1, 0⟩),
    (.pair 3 (.grid 2) (.grid 19) 7, ⟨1, 0⟩),
    (.pair 3 (.grid 9) (.grid 12) 7, ⟨1, 0⟩),
    (.pair 4 (.grid 5) (.grid 15) 7, ⟨1, 0⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells23_ok : cells23.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
