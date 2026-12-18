module

public import Erdos361.Certificates.Row6Small.Checker

/-! # Row 6 small-scale cells (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- Consecutive closed cells and their dual certificates. -/
def cells10 : List Cell := [
  ⟨⟨842419, 95255999⟩, ⟨427163, 47627999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 49, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 41), ⟨1, 3⟩),
    (.pos (.grid 49), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 48) 2, ⟨1, 3⟩),
    (.pair 1 (.grid 5) (.grid 43) 2, ⟨1, 3⟩),
    (.pair 2 (.grid 0) (.grid 47) 2, ⟨1, 1⟩),
    (.pair 2 (.grid 2) (.grid 45) 2, ⟨1, 3⟩),
    (.pair 4 (.grid 0) (.grid 44) 2, ⟨1, 3⟩),
    (.pair 4 (.grid 1) (.grid 43) 2, ⟨1, 3⟩),
    (.pair 5 (.grid 18) (.grid 24) 2, ⟨1, 3⟩),
    (.pair 5 (.grid 20) (.grid 22) 2, ⟨1, 3⟩),
    (.pair 6 (.grid 2) (.grid 39) 2, ⟨1, 3⟩),
    (.pair 6 (.grid 11) (.grid 30) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 4) (.grid 36) 2, ⟨1, 1⟩),
    (.pair 7 (.grid 6) (.grid 34) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 8) (.grid 32) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 11) (.grid 29) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 13) (.grid 27) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 15) (.grid 25) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 17) (.grid 23) 2, ⟨1, 3⟩)]⟩,
  ⟨⟨427163, 47627999⟩, ⟨9, 999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 49, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 40), ⟨1, 3⟩),
    (.pos (.grid 48), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 47) 2, ⟨3, 3⟩),
    (.pair 1 (.grid 1) (.grid 46) 2, ⟨5, 7⟩),
    (.pair 1 (.grid 2) (.grid 45) 2, ⟨1, 7⟩),
    (.pair 2 (.grid 2) (.grid 44) 2, ⟨3, 7⟩),
    (.pair 2 (.grid 4) (.grid 42) 2, ⟨1, 3⟩),
    (.pair 4 (.grid 0) (.grid 43) 2, ⟨1, 7⟩),
    (.pair 5 (.grid 0) (.grid 41) 2, ⟨1, 7⟩),
    (.pair 5 (.grid 1) (.grid 40) 2, ⟨1, 7⟩),
    (.pair 5 (.grid 11) (.grid 30) 2, ⟨3, 7⟩),
    (.pair 5 (.grid 12) (.grid 29) 2, ⟨3, 7⟩),
    (.pair 6 (.grid 2) (.grid 38) 2, ⟨1, 7⟩),
    (.pair 6 (.grid 5) (.grid 35) 2, ⟨1, 7⟩),
    (.pair 6 (.grid 6) (.grid 34) 2, ⟨3, 7⟩),
    (.pair 6 (.grid 16) (.grid 24) 2, ⟨3, 7⟩),
    (.pair 7 (.grid 3) (.grid 36) 2, ⟨1, 7⟩),
    (.pair 7 (.grid 4) (.grid 35) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 8) (.grid 31) 2, ⟨1, 7⟩),
    (.pair 7 (.grid 10) (.grid 29) 2, ⟨1, 7⟩),
    (.pair 7 (.grid 15) (.grid 24) 2, ⟨1, 7⟩),
    (.pair 7 (.grid 17) (.grid 22) 2, ⟨1, 1⟩)]⟩,
  ⟨⟨9, 999⟩, ⟨73, 7999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 48, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 40), ⟨1, 3⟩),
    (.pos (.grid 48), ⟨3, 3⟩),
    (.pair 1 (.grid 0) (.grid 47) 2, ⟨3, 3⟩),
    (.pair 1 (.grid 1) (.grid 46) 2, ⟨1, 3⟩),
    (.pair 1 (.grid 3) (.grid 44) 2, ⟨1, 3⟩),
    (.pair 1 (.grid 5) (.grid 42) 2, ⟨1, 3⟩),
    (.pair 2 (.grid 1) (.grid 45) 2, ⟨1, 3⟩),
    (.pair 4 (.grid 0) (.grid 43) 2, ⟨1, 3⟩),
    (.pair 4 (.grid 1) (.grid 42) 2, ⟨1, 3⟩),
    (.pair 5 (.grid 10) (.grid 31) 2, ⟨1, 3⟩),
    (.pair 5 (.grid 20) (.grid 21) 2, ⟨1, 3⟩),
    (.pair 6 (.grid 4) (.grid 36) 2, ⟨1, 1⟩),
    (.pair 6 (.grid 15) (.grid 25) 2, ⟨1, 3⟩),
    (.pair 6 (.grid 16) (.grid 24) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 2) (.grid 37) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 6) (.grid 33) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 9) (.grid 30) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 10) (.grid 29) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 13) (.grid 26) 2, ⟨1, 3⟩),
    (.pair 7 (.grid 17) (.grid 22) 2, ⟨1, 3⟩)]⟩,
  ⟨⟨73, 7999⟩, ⟨37, 3999⟩, ⟨37, 83⟩, ⟨0, 0⟩, 47, 0, [
    (.shell, ⟨1, 0⟩),
    (.lev (.grid 39), ⟨1, 3⟩),
    (.pos (.grid 47), ⟨3, 3⟩),
    (.half 1 (.grid 0), ⟨1, 7⟩),
    (.half 1 (.grid 42), ⟨1, 7⟩),
    (.pair 1 (.grid 4) (.grid 43) 2, ⟨1, 3⟩),
    (.pair 1 (.grid 5) (.grid 42) 2, ⟨1, 3⟩),
    (.pair 2 (.grid 0) (.grid 45) 2, ⟨3, 7⟩),
    (.pair 2 (.grid 2) (.grid 43) 2, ⟨1, 3⟩),
    (.pair 3 (.grid 0) (.grid 44) 2, ⟨3, 7⟩),
    (.pair 6 (.grid 0) (.grid 39) 2, ⟨1, 7⟩),
    (.pair 6 (.grid 1) (.grid 38) 2, ⟨1, 7⟩),
    (.pair 6 (.grid 2) (.grid 37) 2, ⟨1, 7⟩),
    (.pair 6 (.grid 3) (.grid 36) 2, ⟨3, 7⟩),
    (.pair 6 (.grid 6) (.grid 33) 2, ⟨3, 7⟩),
    (.pair 6 (.grid 7) (.grid 32) 2, ⟨1, 7⟩),
    (.pair 6 (.grid 8) (.grid 31) 2, ⟨1, 7⟩),
    (.pair 6 (.grid 9) (.grid 30) 2, ⟨3, 7⟩),
    (.pair 6 (.grid 12) (.grid 27) 2, ⟨3, 7⟩),
    (.pair 6 (.grid 13) (.grid 26) 2, ⟨1, 7⟩),
    (.pair 6 (.grid 14) (.grid 25) 2, ⟨1, 7⟩),
    (.pair 6 (.grid 15) (.grid 24) 2, ⟨3, 7⟩),
    (.pair 6 (.grid 18) (.grid 21) 2, ⟨3, 7⟩),
    (.pair 6 (.grid 19) (.grid 20) 2, ⟨1, 7⟩)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every cell of this part passes. -/
theorem cells10_ok : cells10.all cellOK = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
