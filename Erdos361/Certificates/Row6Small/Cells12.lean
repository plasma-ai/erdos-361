module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells12 : List Cell := [
  ⟨⟨77, 7999⟩, ⟨39, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 45, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 37), ⟨1, 3⟩),
    (.pos (.grid 45), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 44) 2, ⟨1, 7⟩),
    (.pair 1 (.grid 2) (.grid 42) 2, ⟨1, 7⟩),
    (.pair 1 (.grid 5) (.grid 39) 2, ⟨1, 7⟩),
    (.pair 2 (.grid 0) (.grid 43) 2, ⟨5, 7⟩),
    (.pair 2 (.grid 2) (.grid 41) 2, ⟨1, 3⟩),
    (.pair 3 (.grid 2) (.grid 39) 2, ⟨1, 7⟩),
    (.pair 3 (.grid 3) (.grid 38) 2, ⟨1, 7⟩),
    (.pair 4 (.grid 0) (.grid 40) 2, ⟨1, 7⟩),
    (.pair 4 (.grid 1) (.grid 39) 2, ⟨1, 7⟩),
    (.pair 5 (.grid 0) (.grid 38) 2, ⟨1, 7⟩),
    (.pair 5 (.grid 10) (.grid 28) 2, ⟨3, 7⟩),
    (.pair 5 (.grid 12) (.grid 26) 2, ⟨1, 3⟩),
    (.pair 5 (.grid 15) (.grid 23) 2, ⟨3, 7⟩),
    (.pair 6 (.grid 2) (.grid 35) 2, ⟨1, 7⟩),
    (.pair 6 (.grid 4) (.grid 33) 2, ⟨3, 7⟩),
    (.pair 6 (.grid 5) (.grid 32) 2, ⟨1, 3⟩),
    (.pair 6 (.grid 6) (.grid 31) 2, ⟨1, 3⟩),
    (.pair 6 (.grid 8) (.grid 29) 2, ⟨1, 7⟩),
    (.pair 6 (.grid 11) (.grid 26) 2, ⟨1, 3⟩),
    (.pair 6 (.grid 14) (.grid 23) 2, ⟨1, 7⟩),
    (.pair 6 (.grid 17) (.grid 20) 2, ⟨1, 1⟩)]⟩,
  ⟨⟨39, 3999⟩, ⟨1, 99⟩, ⟨37, 83⟩, ⟨0, 0⟩, 44, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 37), ⟨2, 6⟩),
    (.pos (.grid 44), ⟨5, 6⟩),
    (.pair 1 (.grid 0) (.grid 43) 2, ⟨5, 6⟩),
    (.pair 1 (.grid 1) (.grid 42) 2, ⟨3, 6⟩),
    (.pair 1 (.grid 2) (.grid 41) 2, ⟨1, 6⟩),
    (.pair 1 (.grid 3) (.grid 40) 2, ⟨1, 13⟩),
    (.pair 2 (.grid 3) (.grid 39) 2, ⟨1, 13⟩),
    (.pair 3 (.grid 0) (.grid 40) 2, ⟨3, 13⟩),
    (.pair 3 (.grid 1) (.grid 39) 2, ⟨1, 13⟩),
    (.pair 4 (.grid 0) (.grid 39) 2, ⟨1, 13⟩),
    (.pair 4 (.grid 1) (.grid 38) 2, ⟨3, 13⟩),
    (.pair 5 (.grid 2) (.grid 35) 2, ⟨2, 6⟩),
    (.pair 5 (.grid 3) (.grid 34) 2, ⟨3, 13⟩),
    (.pair 5 (.grid 4) (.grid 33) 2, ⟨3, 13⟩),
    (.pair 5 (.grid 5) (.grid 32) 2, ⟨2, 6⟩),
    (.pair 5 (.grid 7) (.grid 30) 2, ⟨2, 6⟩),
    (.pair 5 (.grid 8) (.grid 29) 2, ⟨3, 13⟩),
    (.pair 5 (.grid 9) (.grid 28) 2, ⟨3, 13⟩),
    (.pair 5 (.grid 10) (.grid 27) 2, ⟨2, 6⟩),
    (.pair 5 (.grid 12) (.grid 25) 2, ⟨2, 6⟩),
    (.pair 5 (.grid 13) (.grid 24) 2, ⟨3, 13⟩),
    (.pair 5 (.grid 14) (.grid 23) 2, ⟨3, 13⟩),
    (.pair 5 (.grid 15) (.grid 22) 2, ⟨2, 6⟩),
    (.pair 5 (.grid 17) (.grid 20) 2, ⟨2, 6⟩),
    (.pair 5 (.grid 18) (.grid 19) 2, ⟨3, 13⟩)]⟩,
  ⟨⟨1, 99⟩, ⟨41, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 43, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 36), ⟨2, 6⟩),
    (.pos (.grid 43), ⟨5, 6⟩),
    (.pair 1 (.grid 0) (.grid 42) 3, ⟨2, 6⟩),
    (.pair 1 (.grid 2) (.grid 40) 3, ⟨2, 6⟩),
    (.pair 1 (.grid 4) (.grid 38) 3, ⟨2, 6⟩),
    (.pair 2 (.grid 0) (.grid 41) 3, ⟨3, 6⟩),
    (.pair 2 (.grid 2) (.grid 39) 3, ⟨1, 6⟩),
    (.pair 3 (.grid 0) (.grid 39) 3, ⟨1, 6⟩),
    (.pair 4 (.grid 0) (.grid 38) 3, ⟨1, 6⟩),
    (.pair 5 (.grid 1) (.grid 35) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 3) (.grid 33) 3, ⟨3, 6⟩),
    (.pair 5 (.grid 5) (.grid 31) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 6) (.grid 30) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 8) (.grid 28) 3, ⟨3, 6⟩),
    (.pair 5 (.grid 10) (.grid 26) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 11) (.grid 25) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 13) (.grid 23) 3, ⟨3, 6⟩),
    (.pair 5 (.grid 15) (.grid 21) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 16) (.grid 20) 3, ⟨2, 6⟩),
    (.pair 5 (.grid 18) (.grid 18) 3, ⟨3, 13⟩)]⟩,
  ⟨⟨41, 3999⟩, ⟨21, 1999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 42, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 35), ⟨2, 6⟩),
    (.pos (.grid 42), ⟨5, 6⟩),
    (.pair 1 (.grid 0) (.grid 41) 3, ⟨1, 6⟩),
    (.pair 1 (.grid 2) (.grid 39) 3, ⟨2, 6⟩),
    (.pair 2 (.grid 0) (.grid 40) 3, ⟨4, 6⟩),
    (.pair 2 (.grid 2) (.grid 38) 3, ⟨1, 13⟩),
    (.pair 2 (.grid 3) (.grid 37) 3, ⟨3, 13⟩),
    (.pair 3 (.grid 0) (.grid 38) 3, ⟨1, 6⟩),
    (.pair 4 (.grid 1) (.grid 36) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 0) (.grid 35) 3, ⟨1, 6⟩),
    (.pair 5 (.grid 1) (.grid 34) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 2) (.grid 33) 3, ⟨3, 13⟩),
    (.pair 5 (.grid 3) (.grid 32) 3, ⟨3, 13⟩),
    (.pair 5 (.grid 4) (.grid 31) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 5) (.grid 30) 3, ⟨3, 6⟩),
    (.pair 5 (.grid 6) (.grid 29) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 7) (.grid 28) 3, ⟨3, 13⟩),
    (.pair 5 (.grid 8) (.grid 27) 3, ⟨3, 13⟩),
    (.pair 5 (.grid 9) (.grid 26) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 10) (.grid 25) 3, ⟨3, 6⟩),
    (.pair 5 (.grid 11) (.grid 24) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 12) (.grid 23) 3, ⟨3, 13⟩),
    (.pair 5 (.grid 13) (.grid 22) 3, ⟨3, 13⟩),
    (.pair 5 (.grid 14) (.grid 21) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 15) (.grid 20) 3, ⟨3, 6⟩),
    (.pair 5 (.grid 16) (.grid 19) 3, ⟨1, 13⟩),
    (.pair 5 (.grid 17) (.grid 18) 3, ⟨3, 13⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells12_ok : cells12.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
