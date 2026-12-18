module

public import Erdos361.Certificates.Row6Short.Checker

/-! # Row 6 short-period cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Short

/-- Consecutive closed cells and their dual certificates. -/
def cells8 : List Cell := [
  ⟨⟨61, 6399⟩, ⟨123, 12799⟩, 47, [
    (.lev 39, ⟨1, 4⟩),
    (.lev 43, ⟨1, 4⟩),
    (.lev 46, ⟨3, 4⟩),
    (.pair 2 0 44, ⟨3, 4⟩),
    (.pair 2 2 42, ⟨1, 4⟩),
    (.pair 3 2 40, ⟨1, 4⟩),
    (.pair 5 2 37, ⟨1, 4⟩),
    (.pair 5 14 25, ⟨2, 4⟩),
    (.pair 6 0 38, ⟨2, 4⟩),
    (.pair 6 5 33, ⟨1, 4⟩),
    (.pair 6 11 27, ⟨1, 4⟩),
    (.pair 6 12 26, ⟨1, 4⟩),
    (.pair 6 15 23, ⟨1, 9⟩),
    (.pair 7 18 19, ⟨1, 4⟩),
    (.pair 8 4 32, ⟨1, 4⟩),
    (.pair 8 6 30, ⟨2, 4⟩),
    (.pair 8 7 29, ⟨1, 4⟩),
    (.pair 8 15 21, ⟨1, 9⟩),
    (.pair 8 17 19, ⟨1, 4⟩)]⟩,
  ⟨⟨123, 12799⟩, ⟨31, 3199⟩, 46, [
    (.lev 38, ⟨2, 6⟩),
    (.lev 44, ⟨1, 6⟩),
    (.lev 45, ⟨3, 6⟩),
    (.site 46, ⟨1, 6⟩),
    (.pair 1 0 45, ⟨1, 6⟩),
    (.pair 1 3 42, ⟨1, 6⟩),
    (.pair 1 4 41, ⟨3, 13⟩),
    (.pair 2 0 43, ⟨5, 13⟩),
    (.pair 2 2 41, ⟨1, 13⟩),
    (.pair 3 0 42, ⟨3, 13⟩),
    (.pair 4 0 40, ⟨1, 13⟩),
    (.pair 5 0 39, ⟨1, 13⟩),
    (.pair 6 0 37, ⟨1, 6⟩),
    (.pair 6 1 36, ⟨1, 6⟩),
    (.pair 6 2 35, ⟨2, 6⟩),
    (.pair 6 3 34, ⟨1, 13⟩),
    (.pair 6 4 33, ⟨1, 13⟩),
    (.pair 6 5 32, ⟨2, 6⟩),
    (.pair 6 6 31, ⟨1, 6⟩),
    (.pair 6 7 30, ⟨1, 6⟩),
    (.pair 6 8 29, ⟨2, 6⟩),
    (.pair 6 9 28, ⟨1, 13⟩),
    (.pair 6 10 27, ⟨1, 13⟩),
    (.pair 6 11 26, ⟨2, 6⟩),
    (.pair 6 12 25, ⟨1, 6⟩),
    (.pair 6 13 24, ⟨1, 6⟩),
    (.pair 6 14 23, ⟨2, 6⟩),
    (.pair 6 15 22, ⟨1, 13⟩),
    (.pair 6 16 21, ⟨1, 13⟩),
    (.pair 6 17 20, ⟨2, 6⟩),
    (.pair 6 18 19, ⟨1, 6⟩)]⟩,
  ⟨⟨31, 3199⟩, ⟨5, 511⟩, 46, [
    (.lev 43, ⟨1, 0⟩),
    (.pair 5 0 38, ⟨1, 0⟩),
    (.pair 6 5 32, ⟨1, 1⟩),
    (.pair 6 18 19, ⟨1, 1⟩),
    (.pair 7 5 31, ⟨1, 1⟩),
    (.pair 7 11 25, ⟨1, 1⟩),
    (.pair 7 12 24, ⟨1, 1⟩)]⟩,
  ⟨⟨5, 511⟩, ⟨251, 25599⟩, 46, [
    (.lev 37, ⟨1, 5⟩),
    (.lev 41, ⟨1, 5⟩),
    (.lev 45, ⟨2, 2⟩),
    (.pair 1 0 44, ⟨2, 2⟩),
    (.pair 2 1 42, ⟨1, 2⟩),
    (.pair 2 4 39, ⟨1, 5⟩),
    (.pair 4 0 40, ⟨1, 2⟩),
    (.pair 5 1 37, ⟨1, 2⟩),
    (.pair 6 4 33, ⟨1, 5⟩),
    (.pair 6 10 27, ⟨1, 1⟩),
    (.pair 7 3 33, ⟨1, 2⟩),
    (.pair 7 6 30, ⟨1, 1⟩),
    (.pair 7 13 23, ⟨1, 1⟩),
    (.pair 7 16 20, ⟨1, 1⟩)]⟩,
  ⟨⟨251, 25599⟩, ⟨63, 6399⟩, 45, [
    (.lev 38, ⟨1, 5⟩),
    (.lev 40, ⟨1, 5⟩),
    (.lev 43, ⟨1, 2⟩),
    (.lev 44, ⟨1, 2⟩),
    (.pair 1 2 42, ⟨1, 5⟩),
    (.pair 2 0 42, ⟨1, 2⟩),
    (.pair 4 0 39, ⟨1, 5⟩),
    (.pair 6 0 36, ⟨1, 1⟩),
    (.pair 6 2 34, ⟨1, 5⟩),
    (.pair 6 3 33, ⟨1, 5⟩),
    (.pair 6 4 32, ⟨1, 5⟩),
    (.pair 6 6 30, ⟨1, 1⟩),
    (.pair 6 8 28, ⟨1, 5⟩),
    (.pair 6 9 27, ⟨1, 5⟩),
    (.pair 6 10 26, ⟨1, 5⟩),
    (.pair 6 12 24, ⟨1, 1⟩),
    (.pair 6 14 22, ⟨1, 5⟩),
    (.pair 6 15 21, ⟨1, 5⟩),
    (.pair 6 16 20, ⟨1, 5⟩),
    (.pair 6 18 18, ⟨1, 3⟩)]⟩,
  ⟨⟨63, 6399⟩, ⟨1, 99⟩, 45, [
    (.lev 36, ⟨1, 4⟩),
    (.lev 43, ⟨2, 4⟩),
    (.lev 44, ⟨2, 4⟩),
    (.pair 1 2 42, ⟨1, 4⟩),
    (.pair 1 4 40, ⟨1, 4⟩),
    (.pair 1 5 39, ⟨1, 4⟩),
    (.pair 2 0 42, ⟨1, 4⟩),
    (.pair 3 0 41, ⟨1, 4⟩),
    (.pair 4 0 39, ⟨1, 4⟩),
    (.pair 6 0 36, ⟨2, 4⟩),
    (.pair 6 3 33, ⟨2, 4⟩),
    (.pair 6 6 30, ⟨3, 4⟩),
    (.pair 6 9 27, ⟨2, 4⟩),
    (.pair 6 12 24, ⟨3, 4⟩),
    (.pair 6 15 21, ⟨2, 4⟩),
    (.pair 6 18 18, ⟨3, 9⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells8_ok : cells8.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Short
