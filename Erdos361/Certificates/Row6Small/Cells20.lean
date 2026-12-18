module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells20 : List Cell := [
  ⟨⟨3, 199⟩, ⟨121, 7999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 29, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 24), ⟨1, 4⟩),
    (.pos (.grid 29), ⟨4, 4⟩),
    (.pair 1 (.grid 0) (.grid 28) 6, ⟨4, 4⟩),
    (.pair 1 (.grid 1) (.grid 27) 6, ⟨3, 4⟩),
    (.pair 1 (.grid 2) (.grid 26) 6, ⟨2, 4⟩),
    (.pair 1 (.grid 3) (.grid 25) 6, ⟨1, 4⟩),
    (.pair 2 (.grid 1) (.grid 25) 6, ⟨1, 4⟩),
    (.pair 3 (.grid 0) (.grid 25) 6, ⟨1, 4⟩),
    (.pair 3 (.grid 3) (.grid 22) 6, ⟨3, 9⟩),
    (.pair 3 (.grid 4) (.grid 21) 6, ⟨1, 4⟩),
    (.pair 4 (.grid 2) (.grid 22) 6, ⟨1, 4⟩),
    (.pair 4 (.grid 3) (.grid 21) 6, ⟨3, 9⟩),
    (.pair 5 (.grid 6) (.grid 17) 6, ⟨1, 1⟩),
    (.pair 5 (.grid 7) (.grid 16) 6, ⟨1, 1⟩),
    (.pair 5 (.grid 11) (.grid 12) 6, ⟨1, 1⟩)]⟩,
  ⟨⟨121, 7999⟩, ⟨61, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 29, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 24), ⟨1, 3⟩),
    (.pos (.grid 28), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 27) 6, ⟨1, 3⟩),
    (.pair 1 (.grid 2) (.grid 25) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 0) (.grid 26) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 0) (.grid 24) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 1) (.grid 23) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 2) (.grid 22) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 3) (.grid 21) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 4) (.grid 20) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 5) (.grid 19) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 6) (.grid 18) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 7) (.grid 17) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 8) (.grid 16) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 9) (.grid 15) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 10) (.grid 14) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 11) (.grid 13) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 12) (.grid 12) 6, ⟨1, 3⟩)]⟩,
  ⟨⟨61, 3999⟩, ⟨31, 1999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 28, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 24), ⟨1, 3⟩),
    (.pos (.grid 28), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 27) 6, ⟨1, 3⟩),
    (.pair 1 (.grid 2) (.grid 25) 6, ⟨1, 3⟩),
    (.pair 2 (.grid 0) (.grid 26) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 1) (.grid 23) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 8) (.grid 16) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 10) (.grid 14) 6, ⟨1, 3⟩),
    (.pair 3 (.grid 11) (.grid 13) 6, ⟨1, 3⟩),
    (.pair 4 (.grid 0) (.grid 23) 6, ⟨1, 3⟩),
    (.pair 4 (.grid 2) (.grid 21) 6, ⟨1, 3⟩),
    (.pair 4 (.grid 3) (.grid 20) 6, ⟨1, 3⟩),
    (.pair 4 (.grid 4) (.grid 19) 6, ⟨1, 1⟩),
    (.pair 4 (.grid 6) (.grid 17) 6, ⟨1, 3⟩),
    (.pair 4 (.grid 7) (.grid 16) 6, ⟨1, 3⟩),
    (.pair 4 (.grid 8) (.grid 15) 6, ⟨1, 3⟩),
    (.pair 4 (.grid 11) (.grid 12) 6, ⟨1, 3⟩)]⟩,
  ⟨⟨31, 1999⟩, ⟨1, 63⟩, ⟨37, 83⟩, ⟨0, 0⟩, 28, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 23), ⟨1, 4⟩),
    (.pos (.grid 28), ⟨4, 4⟩),
    (.pair 1 (.grid 0) (.grid 27) 6, ⟨4, 4⟩),
    (.pair 1 (.grid 1) (.grid 26) 6, ⟨3, 4⟩),
    (.pair 1 (.grid 2) (.grid 25) 6, ⟨2, 4⟩),
    (.pair 1 (.grid 3) (.grid 24) 6, ⟨1, 4⟩),
    (.pair 2 (.grid 0) (.grid 25) 6, ⟨1, 4⟩),
    (.pair 2 (.grid 2) (.grid 23) 6, ⟨1, 9⟩),
    (.pair 3 (.grid 1) (.grid 23) 6, ⟨1, 4⟩),
    (.pair 3 (.grid 3) (.grid 21) 6, ⟨1, 4⟩),
    (.pair 3 (.grid 4) (.grid 20) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 6) (.grid 18) 6, ⟨1, 1⟩),
    (.pair 3 (.grid 11) (.grid 13) 6, ⟨1, 1⟩),
    (.pair 4 (.grid 2) (.grid 21) 6, ⟨3, 9⟩),
    (.pair 4 (.grid 7) (.grid 16) 6, ⟨1, 1⟩),
    (.pair 4 (.grid 9) (.grid 14) 6, ⟨1, 1⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells20_ok : cells20.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
