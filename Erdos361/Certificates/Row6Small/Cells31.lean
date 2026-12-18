module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells31 : List Cell := [
  ⟨⟨11, 399⟩, ⟨7, 249⟩, ⟨723, 3199⟩, ⟨31, 3⟩, 16, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 15), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 14) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 13) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 12) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 11) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 10) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 9) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 8) 6, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 7) 6, ⟨1, 1⟩)]⟩,
  ⟨⟨7, 249⟩, ⟨57, 1999⟩, ⟨711, 3199⟩, ⟨31, 3⟩, 16, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 15), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 14) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 13) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 12) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 11) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 10) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 9) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 8) 0, ⟨1, 0⟩),
    (.pair 1 (.grid 7) (.grid 7) 0, ⟨1, 1⟩)]⟩,
  ⟨⟨57, 1999⟩, ⟨29, 999⟩, ⟨369, 1599⟩, ⟨29, 3⟩, 16, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 13), ⟨1, 1⟩),
    (.pos (.grid 15), ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 13) 11, ⟨1, 1⟩),
    (.pair 1 (.grid 0) (.grid 14) 0, ⟨1, 1⟩),
    (.pair 1 (.grid 1) (.grid 12) 11, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 11) 11, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 10) 11, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 9) 11, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 8) 11, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 7) 11, ⟨1, 0⟩)]⟩,
  ⟨⟨29, 999⟩, ⟨3, 99⟩, ⟨73, 319⟩, ⟨29, 3⟩, 15, 0, [
    (.shell, ⟨1, 0⟩),
    (.pos (.grid 14), ⟨1, 0⟩),
    (.pair 1 (.grid 0) (.grid 13) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 1) (.grid 12) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 2) (.grid 11) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 3) (.grid 10) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 4) (.grid 9) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 5) (.grid 8) 8, ⟨1, 0⟩),
    (.pair 1 (.grid 6) (.grid 7) 8, ⟨1, 0⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells31_ok : cells31.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
