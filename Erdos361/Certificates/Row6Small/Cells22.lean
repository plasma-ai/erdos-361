module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells22 : List Cell := [
  ⟨⟨33, 1999⟩, ⟨67, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 26, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 23), ⟨1, 2⟩),
    (.pos (.grid 26), ⟨2, 2⟩),
    (.pair 1 (.grid 0) (.grid 25) 6, ⟨1, 2⟩),
    (.pair 2 (.grid 0) (.grid 24) 6, ⟨1, 2⟩),
    (.pair 3 (.grid 0) (.grid 22) 6, ⟨1, 2⟩),
    (.pair 3 (.grid 1) (.grid 21) 6, ⟨1, 2⟩),
    (.pair 3 (.grid 2) (.grid 20) 6, ⟨1, 2⟩),
    (.pair 3 (.grid 3) (.grid 19) 6, ⟨1, 2⟩),
    (.pair 3 (.grid 4) (.grid 18) 6, ⟨1, 2⟩),
    (.pair 3 (.grid 5) (.grid 17) 6, ⟨1, 2⟩),
    (.pair 3 (.grid 6) (.grid 16) 6, ⟨1, 2⟩),
    (.pair 3 (.grid 7) (.grid 15) 6, ⟨1, 2⟩),
    (.pair 3 (.grid 8) (.grid 14) 6, ⟨1, 2⟩),
    (.pair 3 (.grid 9) (.grid 13) 6, ⟨1, 2⟩),
    (.pair 3 (.grid 10) (.grid 12) 6, ⟨1, 2⟩),
    (.pair 3 (.grid 11) (.grid 11) 6, ⟨1, 5⟩)]⟩,
  ⟨⟨67, 3999⟩, ⟨27, 1599⟩, ⟨37, 83⟩, ⟨0, 0⟩, 26, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 22), ⟨1, 3⟩),
    (.pos (.grid 26), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 25) 6, ⟨3, 3⟩),
    (.pair 1 (.grid 1) (.grid 24) 6, ⟨1, 1⟩),
    (.pair 1 (.grid 2) (.grid 23) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 2) (.grid 21) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 4) (.grid 19) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 1) (.grid 21) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 3) (.grid 19) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 4) (.grid 18) 6, ⟨1, 1⟩),
    (.pair 4 (.grid 0) (.grid 21) 6, ⟨1, 3⟩),
    (.pair 4 (.grid 6) (.grid 15) 6, ⟨1, 1⟩),
    (.pair 4 (.grid 7) (.grid 14) 6, ⟨1, 1⟩),
    (.pair 4 (.grid 10) (.grid 11) 6, ⟨1, 1⟩)]⟩,
  ⟨⟨27, 1599⟩, ⟨541, 31999⟩, ⟨37, 83⟩, ⟨1, 3⟩, 26, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 22), ⟨1, 3⟩),
    (.pos (.grid 26), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 25) 6, ⟨3, 3⟩),
    (.pair 1 (.grid 1) (.grid 24) 6, ⟨1, 1⟩),
    (.pair 1 (.grid 2) (.grid 23) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 0) (.grid 23) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 2) (.grid 21) 6, ⟨1, 1⟩),
    (.pair 2 (.grid 3) (.grid 20) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 5) (.grid 18) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 10) (.grid 13) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 1) (.grid 21) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 4) (.grid 18) 6, ⟨3, 3⟩),
    (.pair 3 (.grid 7) (.grid 15) 6, ⟨1, 0⟩),
    (.pair 3 (.grid 10) (.grid 12) 6, ⟨1, 1⟩)]⟩,
  ⟨⟨541, 31999⟩, ⟨271, 15999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 26, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 25), ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 18) 6, ⟨1, 1⟩),
    (.pair 2 (.grid 0) (.grid 23) 6, ⟨1, 0⟩),
    (.pair 2 (.grid 7) (.grid 16) 6, ⟨1, 1⟩),
    (.pair 2 (.grid 10) (.grid 13) 6, ⟨1, 1⟩),
    (.pair 4 (.grid 2) (.grid 19) 6, ⟨1, 0⟩),
    (.pair 4 (.grid 6) (.grid 15) 6, ⟨1, 1⟩),
    (.pair 4 (.grid 9) (.grid 12) 6, ⟨1, 1⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells22_ok : cells22.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
