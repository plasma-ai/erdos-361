module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells13 : List Cell := [
  ⟨⟨21, 1999⟩, ⟨43, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 41, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 35), ⟨1, 2⟩),
    (.pos (.grid 41), ⟨2, 2⟩),
    (.pair 2 (.grid 0) (.grid 39) 3, ⟨2, 2⟩),
    (.pair 2 (.grid 2) (.grid 37) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 0) (.grid 34) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 2) (.grid 32) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 4) (.grid 30) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 5) (.grid 29) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 7) (.grid 27) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 9) (.grid 25) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 10) (.grid 24) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 12) (.grid 22) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 14) (.grid 20) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 15) (.grid 19) 3, ⟨1, 2⟩),
    (.pair 5 (.grid 17) (.grid 17) 3, ⟨1, 5⟩)]⟩,
  ⟨⟨43, 3999⟩, ⟨11, 999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 40, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 33), ⟨2, 6⟩),
    (.pos (.grid 40), ⟨5, 6⟩),
    (.pair 1 (.grid 0) (.grid 39) 3, ⟨2, 6⟩),
    (.pair 1 (.grid 2) (.grid 37) 3, ⟨3, 13⟩),
    (.pair 2 (.grid 0) (.grid 38) 3, ⟨3, 6⟩),
    (.pair 3 (.grid 0) (.grid 36) 3, ⟨1, 13⟩),
    (.pair 3 (.grid 1) (.grid 35) 3, ⟨1, 13⟩),
    (.pair 3 (.grid 2) (.grid 34) 3, ⟨1, 6⟩),
    (.pair 4 (.grid 0) (.grid 35) 3, ⟨3, 13⟩),
    (.pair 4 (.grid 1) (.grid 34) 3, ⟨1, 6⟩),
    (.pair 5 (.grid 1) (.grid 32) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 2) (.grid 31) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 3) (.grid 30) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 4) (.grid 29) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 5) (.grid 28) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 6) (.grid 27) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 7) (.grid 26) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 8) (.grid 25) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 9) (.grid 24) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 10) (.grid 23) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 11) (.grid 22) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 12) (.grid 21) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 13) (.grid 20) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 14) (.grid 19) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 15) (.grid 18) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 16) (.grid 17) 3, ⟨1, 13⟩)]⟩,
  ⟨⟨11, 999⟩, ⟨89, 7999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 39, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 33), ⟨1, 5⟩),
    (.pos (.grid 39), ⟨5, 5⟩),
    (.pair 1 (.grid 0) (.grid 38) 3, ⟨1, 1⟩),
    (.pair 2 (.grid 0) (.grid 37) 3, ⟨1, 2⟩),
    (.pair 2 (.grid 1) (.grid 36) 3, ⟨1, 2⟩),
    (.pair 2 (.grid 2) (.grid 35) 3, ⟨1, 5⟩),
    (.pair 2 (.grid 3) (.grid 34) 3, ⟨1, 5⟩),
    (.pair 3 (.grid 1) (.grid 34) 3, ⟨1, 5⟩),
    (.pair 3 (.grid 3) (.grid 32) 3, ⟨1, 5⟩),
    (.pair 3 (.grid 5) (.grid 30) 3, ⟨1, 5⟩),
    (.pair 3 (.grid 9) (.grid 26) 3, ⟨1, 11⟩),
    (.pair 3 (.grid 15) (.grid 20) 3, ⟨5, 11⟩),
    (.pair 3 (.grid 17) (.grid 18) 3, ⟨5, 11⟩),
    (.pair 4 (.grid 0) (.grid 34) 3, ⟨1, 5⟩),
    (.pair 5 (.grid 2) (.grid 31) 3, ⟨1, 5⟩),
    (.pair 5 (.grid 4) (.grid 29) 3, ⟨1, 1⟩),
    (.pair 5 (.grid 7) (.grid 26) 3, ⟨1, 5⟩),
    (.pair 5 (.grid 8) (.grid 25) 3, ⟨1, 5⟩),
    (.pair 5 (.grid 12) (.grid 21) 3, ⟨5, 11⟩),
    (.pair 6 (.grid 6) (.grid 26) 3, ⟨1, 5⟩),
    (.pair 6 (.grid 9) (.grid 23) 3, ⟨5, 11⟩),
    (.pair 6 (.grid 13) (.grid 19) 3, ⟨1, 5⟩)]⟩,
  ⟨⟨89, 7999⟩, ⟨9, 799⟩, ⟨37, 83⟩, ⟨0, 0⟩, 39, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 32), ⟨2, 6⟩),
    (.pos (.grid 39), ⟨5, 6⟩),
    (.pair 1 (.grid 0) (.grid 38) 3, ⟨5, 6⟩),
    (.pair 1 (.grid 1) (.grid 37) 3, ⟨3, 6⟩),
    (.pair 1 (.grid 2) (.grid 36) 3, ⟨1, 6⟩),
    (.pair 1 (.grid 4) (.grid 34) 3, ⟨1, 13⟩),
    (.pair 2 (.grid 3) (.grid 33) 3, ⟨1, 13⟩),
    (.pair 3 (.grid 0) (.grid 35) 3, ⟨2, 6⟩),
    (.pair 3 (.grid 1) (.grid 34) 3, ⟨2, 6⟩),
    (.pair 3 (.grid 2) (.grid 33) 3, ⟨1, 6⟩),
    (.pair 4 (.grid 2) (.grid 31) 3, ⟨1, 6⟩),
    (.pair 4 (.grid 3) (.grid 30) 3, ⟨5, 13⟩),
    (.pair 4 (.grid 5) (.grid 28) 3, ⟨2, 6⟩),
    (.pair 4 (.grid 7) (.grid 26) 3, ⟨5, 13⟩),
    (.pair 4 (.grid 9) (.grid 24) 3, ⟨1, 1⟩),
    (.pair 4 (.grid 11) (.grid 22) 3, ⟨1, 1⟩),
    (.pair 4 (.grid 15) (.grid 18) 3, ⟨1, 1⟩),
    (.pair 5 (.grid 4) (.grid 28) 3, ⟨3, 13⟩),
    (.pair 5 (.grid 6) (.grid 26) 3, ⟨1, 6⟩),
    (.pair 5 (.grid 13) (.grid 19) 3, ⟨1, 1⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells13_ok : cells13.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
