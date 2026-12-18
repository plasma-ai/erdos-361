module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells16 : List Cell := [
  ⟨⟨99, 7999⟩, ⟨1, 79⟩, ⟨37, 83⟩, ⟨0, 0⟩, 35, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 29), ⟨1, 2⟩),
    (.pos (.grid 35), ⟨2, 2⟩),
    (.pair 1 (.grid 0) (.grid 34) 4, ⟨2, 2⟩),
    (.pair 1 (.grid 1) (.grid 33) 4, ⟨1, 2⟩),
    (.pair 1 (.grid 2) (.grid 32) 4, ⟨1, 2⟩),
    (.pair 1 (.grid 3) (.grid 31) 4, ⟨1, 5⟩),
    (.pair 2 (.grid 0) (.grid 32) 4, ⟨1, 2⟩),
    (.pair 2 (.grid 2) (.grid 30) 4, ⟨1, 5⟩),
    (.pair 4 (.grid 1) (.grid 28) 4, ⟨1, 2⟩),
    (.pair 4 (.grid 2) (.grid 27) 4, ⟨1, 5⟩),
    (.pair 4 (.grid 3) (.grid 26) 4, ⟨1, 5⟩),
    (.pair 4 (.grid 4) (.grid 25) 4, ⟨1, 2⟩),
    (.pair 4 (.grid 5) (.grid 24) 4, ⟨1, 2⟩),
    (.pair 4 (.grid 6) (.grid 23) 4, ⟨1, 5⟩),
    (.pair 4 (.grid 7) (.grid 22) 4, ⟨1, 5⟩),
    (.pair 4 (.grid 8) (.grid 21) 4, ⟨1, 2⟩),
    (.pair 4 (.grid 9) (.grid 20) 4, ⟨1, 2⟩),
    (.pair 4 (.grid 10) (.grid 19) 4, ⟨1, 5⟩),
    (.pair 4 (.grid 11) (.grid 18) 4, ⟨1, 5⟩),
    (.pair 4 (.grid 12) (.grid 17) 4, ⟨1, 2⟩),
    (.pair 4 (.grid 13) (.grid 16) 4, ⟨1, 2⟩),
    (.pair 4 (.grid 14) (.grid 15) 4, ⟨1, 5⟩)]⟩,
  ⟨⟨1, 79⟩, ⟨51, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 34, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 29), ⟨1, 4⟩),
    (.pos (.grid 34), ⟨4, 4⟩),
    (.pair 1 (.grid 0) (.grid 33) 4, ⟨4, 4⟩),
    (.pair 1 (.grid 1) (.grid 32) 4, ⟨2, 4⟩),
    (.pair 2 (.grid 1) (.grid 31) 0, ⟨1, 4⟩),
    (.pair 2 (.grid 2) (.grid 30) 0, ⟨1, 4⟩),
    (.pair 3 (.grid 1) (.grid 29) 4, ⟨1, 4⟩),
    (.pair 3 (.grid 4) (.grid 26) 4, ⟨3, 9⟩),
    (.pair 3 (.grid 13) (.grid 17) 4, ⟨1, 1⟩),
    (.pair 4 (.grid 0) (.grid 29) 0, ⟨1, 4⟩),
    (.pair 4 (.grid 4) (.grid 25) 0, ⟨3, 9⟩),
    (.pair 5 (.grid 2) (.grid 26) 0, ⟨1, 4⟩),
    (.pair 5 (.grid 3) (.grid 25) 0, ⟨1, 4⟩),
    (.pair 5 (.grid 7) (.grid 21) 0, ⟨1, 1⟩),
    (.pair 5 (.grid 8) (.grid 20) 0, ⟨1, 1⟩),
    (.pair 5 (.grid 12) (.grid 16) 0, ⟨1, 1⟩)]⟩,
  ⟨⟨51, 3999⟩, ⟨13, 999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 34, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 28), ⟨1, 2⟩),
    (.pos (.grid 34), ⟨2, 2⟩),
    (.pair 1 (.grid 0) (.grid 33) 0, ⟨2, 2⟩),
    (.pair 1 (.grid 1) (.grid 32) 0, ⟨1, 2⟩),
    (.pair 1 (.grid 3) (.grid 30) 0, ⟨1, 2⟩),
    (.pair 2 (.grid 0) (.grid 31) 2, ⟨1, 2⟩),
    (.pair 2 (.grid 1) (.grid 30) 2, ⟨1, 2⟩),
    (.pair 4 (.grid 2) (.grid 26) 2, ⟨2, 2⟩),
    (.pair 4 (.grid 4) (.grid 24) 2, ⟨1, 2⟩),
    (.pair 4 (.grid 6) (.grid 22) 2, ⟨2, 2⟩),
    (.pair 4 (.grid 8) (.grid 20) 2, ⟨1, 2⟩),
    (.pair 4 (.grid 10) (.grid 18) 2, ⟨2, 2⟩),
    (.pair 4 (.grid 12) (.grid 16) 2, ⟨1, 2⟩),
    (.pair 4 (.grid 14) (.grid 14) 2, ⟨1, 2⟩)]⟩,
  ⟨⟨13, 999⟩, ⟨53, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 33, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 28), ⟨1, 4⟩),
    (.pos (.grid 33), ⟨4, 4⟩),
    (.pair 1 (.grid 0) (.grid 32) 1, ⟨1, 4⟩),
    (.pair 1 (.grid 2) (.grid 30) 1, ⟨1, 4⟩),
    (.pair 2 (.grid 0) (.grid 31) 0, ⟨3, 4⟩),
    (.pair 2 (.grid 2) (.grid 29) 0, ⟨1, 4⟩),
    (.pair 3 (.grid 0) (.grid 29) 1, ⟨1, 4⟩),
    (.pair 3 (.grid 1) (.grid 28) 1, ⟨1, 4⟩),
    (.pair 3 (.grid 8) (.grid 21) 1, ⟨2, 4⟩),
    (.pair 3 (.grid 11) (.grid 18) 1, ⟨2, 4⟩),
    (.pair 3 (.grid 12) (.grid 17) 1, ⟨1, 9⟩),
    (.pair 4 (.grid 4) (.grid 24) 0, ⟨2, 4⟩),
    (.pair 5 (.grid 2) (.grid 25) 0, ⟨1, 4⟩),
    (.pair 5 (.grid 3) (.grid 24) 0, ⟨2, 4⟩),
    (.pair 5 (.grid 7) (.grid 20) 0, ⟨1, 4⟩),
    (.pair 5 (.grid 8) (.grid 19) 0, ⟨2, 4⟩),
    (.pair 5 (.grid 12) (.grid 15) 0, ⟨1, 9⟩),
    (.pair 5 (.grid 13) (.grid 14) 0, ⟨2, 4⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells16_ok : cells16.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
