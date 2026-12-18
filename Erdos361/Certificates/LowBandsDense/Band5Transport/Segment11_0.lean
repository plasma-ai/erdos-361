module

public import Erdos361.Certificates.LowBandsDense.Band5Transport.Supports

/-! # Exact Band 5 transport duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Transport

/-- Cutoff segment 0 for prime 11. -/
def segment11_0 : Segment :=
  ⟨(4 / 21), (26 / 135), 2, (-1 / 10), false⟩

/-- The support trees for segment 0 at prime 11. -/
def entries11_0 : List Entry := [
  (([0, 1, 2], 1), .dual [(.shifted [2, 2, 2, 2, 2], (1 / 5)), (.box 2, 1), (.pair 0 1, 1), (.upper, (2 / 5))]),
  (([0, 1, 2], 2), .dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.box 2, 1), (.pair 0 1, 1), (.upper, (1 / 2))]),
  (([0, 1, 2, 3], 1), .dual [(.shifted [2, 2, 3, 3], (1 / 2)), (.box 3, 1), (.box 2, 1), (.pair 0 1, 1), (.upper, 2)]),
  (([0, 1, 3], 1), .dual [(.shifted [1, 3, 3, 3], (1 / 3)), (.box 3, 1), (.box 1, (1 / 3)), (.pair 0 1, (2 / 3)), (.pair 0 0, (1 / 6)), (.upper, (5 / 6))]),
  (([0, 1, 4], 1), .dual [(.shifted [1, 1, 4, 4], (1 / 2)), (.box 4, 1), (.box 1, 1), (.pair 0 0, (1 / 2)), (.upper, (3 / 2))]),
  (([0, 1, 4, 8], 8), .dual [(.shifted [1, 1, 8, 8], (1 / 2)), (.box 8, 1), (.pair 4 4, (1 / 2)), (.box 1, 1), (.pair 0 0, (1 / 2)), (.upper, 2)]),
  (([0, 1, 6], 1), .dual [(.shifted [1, 1, 1, 1, 6], (1 / 4)), (.box 6, (1 / 4)), (.pair 6 6, (3 / 8)), (.box 1, 1), (.pair 0 0, (1 / 2)), (.upper, (5 / 8))]),
  (([0, 1, 8], 8), .dual [(.shifted [1, 1, 8, 8], (1 / 2)), (.box 8, 1), (.box 1, 1), (.pair 0 0, (1 / 2)), (.upper, (3 / 2))]),
  (([0, 2, 3], 0), .dual [(.shifted [2, 2, 2, 2, 2, 2], (1 / 6)), (.box 2, 1), (.pair 0 3, 1), (.upper, (1 / 3))]),
  (([0, 2, 5], 2), .dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.shifted [5, 5, 5, 5, 5, 5], (1 / 6)), (.box 5, 1), (.box 2, 1), (.pair 0 0, (1 / 2)), (.upper, (4 / 3))]),
  (([0, 2, 7], 0), .dual [(.shifted [2, 7, 7, 7], (1 / 4)), (.box 7, (3 / 4)), (.box 2, (1 / 4)), (.pair 0 7, (1 / 4)), (.pair 0 2, (3 / 4)), (.upper, (1 / 2))]),
  (([0, 2, 7], 2), .dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.box 2, 1), (.pair 0 7, 1), (.upper, (1 / 2))]),
  (([0, 2, 7, 9], 2), .dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.shifted [7, 7, 7, 9], (1 / 3)), (.box 9, (1 / 3)), (.pair 9 9, (1 / 3)), (.box 7, 1), (.box 2, 1), (.pair 0 0, (1 / 2)), (.upper, (7 / 3))]),
  (([0, 2, 9], 0), .split 0 (.dual [(.shifted [2, 2, 2, 2, 2, 2], (1 / 6)), (.shifted [9, 9, 9, 9, 9], (1 / 5)), (.box 9, 1), (.box 2, 1), (.upper, (37 / 30)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 9, (5 / 3)), (.box 2, 1), (.upper, (5 / 3)), (.zero [2, 2, 2, 2, 2, 2], (1 / 6)), (.zero [9, 9, 9, 9, 9], (1 / 3))])),
  (([0, 2, 9], 2), .split 0 (.dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.box 9, 1), (.box 2, 1), (.closure [9, 9], (1 / 2)), (.upper, (1 / 2)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 9, (5 / 3)), (.box 2, 1), (.upper, (5 / 3)), (.zero [2, 2, 2, 2, 2, 2], (1 / 6)), (.zero [9, 9, 9, 9, 9], (1 / 3))])),
  (([0, 3, 5], 0), .dual [(.shifted [3, 5, 5, 5, 5], (1 / 4)), (.box 5, 1), (.box 3, (1 / 4)), (.pair 0 3, 1), (.upper, (3 / 4))]),
  (([0, 3, 5, 8], 0), .dual [(.shifted [3, 3, 3, 3], (1 / 4)), (.shifted [5, 5, 5, 8], (1 / 4)), (.box 8, (1 / 4)), (.box 5, (3 / 4)), (.box 3, 1), (.pair 0 8, (3 / 4)), (.pair 0 5, (1 / 4)), (.upper, 2)]),
  (([0, 3, 7], 0), .split 0 (.dual [(.shifted [3, 3, 3, 3], (1 / 4)), (.pair 7 7, (1 / 2)), (.box 3, 1), (.upper, (1 / 2)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 7, 1), (.box 3, (79997 / 22)), (.upper, (49994 / 11)), (.denseHalf 0, (19991 / 22)), (.zero [3, 3, 3, 3], (59995 / 66)), (.zero [3, 7, 7, 7, 7, 7, 7], (1 / 6))])),
  (([0, 3, 8], 0), .split 0 (.dual [(.shifted [3, 3, 3, 3], (1 / 4)), (.box 8, 1), (.box 3, 1), (.closure [8, 8], (1 / 2)), (.upper, (1 / 2)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 8, 1), (.box 3, (279988 / 77)), (.upper, (699915 / 154)), (.denseHalf 0, (139939 / 154)), (.zero [3, 3, 3, 3], (69997 / 77)), (.zero [8, 8, 8, 8, 8, 8, 8], (1 / 7))])),
  (([0, 3, 8], 8), .dual [(.shifted [8, 8, 8, 8, 8], (1 / 5)), (.box 8, 1), (.pair 0 3, 1), (.upper, (2 / 5))]),
  (([0, 4, 7], 7), .dual [(.shifted [4, 4, 4, 4, 4], (1 / 5)), (.shifted [7, 7, 7, 7, 7, 7], (1 / 6)), (.box 7, 1), (.box 4, 1), (.pair 0 0, (1 / 2)), (.upper, (37 / 30))]),
  (([0, 4, 8], 8), .dual [(.shifted [8, 8, 8, 8, 8], (1 / 5)), (.box 8, 1), (.pair 4 4, (1 / 2)), (.pair 0 0, (1 / 2)), (.upper, (2 / 5))]),
  (([0, 5, 6], 5), .dual [(.shifted [6, 6, 6, 6], (1 / 4)), (.box 6, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.closure [5, 5], (1 / 2)), (.upper, (1 / 2))]),
  (([0, 5, 6, 10], 5), .dual [(.shifted [5, 10, 10, 10], (1 / 3)), (.shifted [6, 6, 6, 6], (1 / 4)), (.box 10, 1), (.box 6, 1), (.box 5, (1 / 3)), (.pair 0 5, (2 / 3)), (.pair 0 0, (1 / 6)), (.upper, (7 / 3))]),
  (([0, 5, 7], 5), .dual [(.shifted [5, 5, 7, 7], (1 / 2)), (.box 7, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.upper, (3 / 2))]),
  (([0, 5, 7], 7), .dual [(.shifted [5, 5, 5, 5], (1 / 4)), (.shifted [7, 7, 7, 7, 7, 7], (1 / 6)), (.box 7, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.upper, (4 / 3))]),
  (([0, 5, 7, 9], 5), .dual [(.shifted [5, 5, 7, 7], (1 / 2)), (.pair 9 9, (1 / 2)), (.box 7, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.upper, 2)]),
  (([0, 5, 8], 0), .dual [(.shifted [5, 5, 5, 8], (1 / 4)), (.box 8, (1 / 4)), (.box 5, (3 / 4)), (.pair 0 8, (3 / 4)), (.pair 0 5, (1 / 4)), (.upper, (1 / 2))]),
  (([0, 5, 9], 5), .dual [(.shifted [5, 5, 5, 9], (1 / 3)), (.box 9, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.closure [9, 9], (1 / 3)), (.upper, (5 / 6))]),
  (([0, 5, 10], 0), .split 0 (.dual [(.shifted [5, 5, 5, 5, 5, 5, 5, 10], (1 / 9)), (.shifted [5, 10, 10, 10, 10], (2 / 9)), (.box 10, 1), (.box 5, 1), (.upper, (7 / 6)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 10, (7 / 4)), (.box 5, 1), (.upper, (7 / 4)), (.zero [5, 5, 5, 5, 5, 5, 5, 10], (1 / 12)), (.zero [5, 10, 10, 10, 10], (5 / 12))])),
  (([0, 5, 10], 5), .split 0 (.dual [(.shifted [5, 5, 5, 5, 5, 10], (1 / 7)), (.shifted [5, 10, 10, 10], (2 / 7)), (.box 10, 1), (.box 5, 1), (.upper, (19 / 14)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 10, (7 / 4)), (.box 5, 1), (.upper, (7 / 4)), (.zero [5, 5, 5, 5, 5, 5, 5, 10], (1 / 12)), (.zero [5, 10, 10, 10, 10], (5 / 12))])),
  (([0, 6, 10], 10), .dual [(.shifted [6, 6, 6, 6, 6, 6], (1 / 9)), (.shifted [6, 10, 10, 10], (1 / 3)), (.box 10, 1), (.box 6, 1), (.pair 0 0, (1 / 2)), (.upper, (25 / 18))]),
  (([0, 7, 8], 7), .dual [(.shifted [7, 7, 7, 7, 7, 7], (1 / 9)), (.shifted [7, 8, 8, 8], (1 / 3)), (.box 8, 1), (.box 7, 1), (.pair 0 0, (1 / 2)), (.upper, (25 / 18))]),
  (([0, 7, 10], 0), .dual [(.shifted [7, 7, 10, 10], (1 / 4)), (.box 10, (1 / 2)), (.box 7, (1 / 2)), (.pair 0 10, (1 / 2)), (.pair 0 7, (1 / 2)), (.upper, (1 / 2))]),
  (([0, 8, 9], 0), .dual [(.shifted [8, 8, 9, 9], (1 / 4)), (.box 9, (1 / 2)), (.box 8, (1 / 2)), (.pair 0 9, (1 / 2)), (.pair 0 8, (1 / 2)), (.upper, (1 / 2))]),
  (([0, 8, 9, 10], 0), .dual [(.shifted [8, 8, 9, 9], (1 / 2)), (.box 9, 1), (.box 8, 1), (.pair 0 10, 1), (.upper, 2)]),
  (([0, 8, 10], 0), .dual [(.shifted [8, 8, 8, 10], (1 / 4)), (.box 10, (1 / 4)), (.box 8, (3 / 4)), (.pair 0 10, (3 / 4)), (.pair 0 8, (1 / 4)), (.upper, (1 / 2))]),
  (([0, 8, 10], 10), .dual [(.shifted [8, 8, 10, 10], (1 / 4)), (.box 10, (1 / 2)), (.box 8, (1 / 2)), (.pair 0 10, (1 / 2)), (.pair 0 8, (1 / 2)), (.upper, (1 / 2))]),
  (([0, 9, 10], 0), .split 0 (.split 9 (.split 10 (.dual [(.shifted [9, 9, 9, 9, 9], (1 / 5)), (.box 9, 1), (.upper, (2 / 5)), (.sparseHalf 0, (1 / 2)), (.sparseHalf 10, (1 / 2))]) (.dual [(.box 9, (30003 / 11)), (.upper, (49994 / 11)), (.sparseHalf 0, (1 / 2)), (.denseHalf 10, (39993 / 22)), (.dense 10 [9, 9, 9, 10, 10, 10, 10], (10001 / 11))])) (.dual [(.pair 9 10, 1), (.upper, (16663 / 4)), (.sparseHalf 0, (1 / 2)), (.denseHalf 9, (16665 / 4)), (.dense 9 [9, 9, 9, 9, 9], (3333 / 2))])) (.dual [(.box 10, 1), (.box 9, 2), (.upper, 2), (.zero [9, 9, 9, 9, 9], (1 / 4)), (.zero [9, 9, 9, 10, 10, 10, 10], (1 / 4))])),
  (([0, 9, 10], 10), .split 0 (.dual [(.shifted [9, 9, 9, 9], (5 / 24)), (.shifted [9, 10, 10, 10, 10, 10, 10], (1 / 6)), (.box 10, 1), (.box 9, 1), (.upper, (5 / 4)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 10, 1), (.box 9, 2), (.upper, 2), (.zero [9, 9, 9, 9, 9], (3 / 8)), (.zero [9, 10, 10, 10, 10, 10, 10, 10, 10], (1 / 8))])),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- All trees for segment 0 at prime 11 pass. -/
theorem checked11_0 : entriesOK 11 segment11_0 entries11_0 = true := by
  decide +kernel

/-- The scaled affine mass bound for segment 0 at prime 11. -/
theorem bound11_0 {A : List ℕ} {r : ℕ} {s : ℝ} {m z : ℕ → ℝ}
    (he : Eligible 11 A r segment11_0.restricted)
    (hs : (segment11_0.lo : ℝ) ≤ s) (ht : s ≤ (segment11_0.hi : ℝ))
    (hp : Physical 11 A r s (segment11_0.top s) m z) :
    (A.map m).sum ≤ (segment11_0.slope : ℝ) * s + (segment11_0.intercept : ℝ) :=
  entriesOK_sound checked11_0 he hs ht hp

end Erdos361.Certificates.Band5Transport
