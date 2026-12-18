module

public import Erdos361.Certificates.LowBandsDense.Band5Transport.Supports

/-! # Exact Band 5 transport duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Transport

/-- Cutoff segment 1 for prime 11. -/
def segment11_1 : Segment :=
  ⟨(26 / 135), (1 / 5), 11, (-11 / 6), false⟩

/-- The support trees for segment 1 at prime 11. -/
def entries11_1 : List Entry := [
  (([0, 1, 2], 1), .dual [(.shifted [2, 2, 2, 2, 2], (1 / 5)), (.box 2, 1), (.pair 0 1, 1), (.lower, (43 / 5))]),
  (([0, 1, 2], 2), .dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.box 2, 1), (.pair 0 1, 1), (.lower, (17 / 2))]),
  (([0, 1, 2, 3], 1), .dual [(.shifted [2, 2, 3, 3], (1 / 2)), (.box 3, 1), (.box 2, 1), (.pair 0 1, 1), (.lower, 7)]),
  (([0, 1, 3], 1), .dual [(.shifted [1, 3, 3, 3], (1 / 3)), (.box 3, 1), (.box 1, 1), (.pair 0 0, (1 / 2)), (.closure [1, 1], (1 / 3)), (.lower, (49 / 6))]),
  (([0, 1, 4], 1), .dual [(.shifted [1, 1, 4, 4], (1 / 2)), (.box 4, 1), (.box 1, 1), (.pair 0 0, (1 / 2)), (.lower, (15 / 2))]),
  (([0, 1, 4, 8], 8), .dual [(.shifted [1, 1, 8, 8], (1 / 2)), (.box 8, 1), (.pair 4 4, (1 / 2)), (.box 1, 1), (.pair 0 0, (1 / 2)), (.lower, 7)]),
  (([0, 1, 6], 1), .dual [(.shifted [1, 1, 1, 1, 6], (1 / 4)), (.box 6, (1 / 4)), (.pair 6 6, (3 / 8)), (.box 1, 1), (.pair 0 0, (1 / 2)), (.lower, (67 / 8))]),
  (([0, 1, 8], 8), .dual [(.shifted [1, 1, 8, 8], (1 / 2)), (.box 8, 1), (.box 1, 1), (.pair 0 0, (1 / 2)), (.lower, (15 / 2))]),
  (([0, 2, 3], 0), .dual [(.shifted [2, 2, 2, 2, 2, 2], (1 / 6)), (.box 2, 1), (.pair 0 3, 1), (.lower, (26 / 3))]),
  (([0, 2, 5], 2), .dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.shifted [5, 5, 5, 5, 5, 5], (1 / 6)), (.box 5, 1), (.box 2, 1), (.pair 0 0, (1 / 2)), (.lower, (23 / 3))]),
  (([0, 2, 7], 0), .dual [(.shifted [2, 7, 7, 7], (1 / 4)), (.box 7, (3 / 4)), (.box 2, (1 / 4)), (.pair 0 7, (1 / 4)), (.pair 0 2, (3 / 4)), (.lower, (17 / 2))]),
  (([0, 2, 7], 2), .dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.box 2, 1), (.pair 0 7, 1), (.lower, (17 / 2))]),
  (([0, 2, 7, 9], 2), .dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.shifted [7, 7, 7, 9], (1 / 3)), (.box 9, (1 / 3)), (.pair 9 9, (1 / 3)), (.box 7, 1), (.box 2, 1), (.pair 0 0, (1 / 2)), (.lower, (20 / 3))]),
  (([0, 2, 9], 0), .split 0 (.dual [(.shifted [2, 2, 2, 2, 2, 2], (1 / 6)), (.shifted [9, 9, 9, 9, 9], (1 / 5)), (.box 9, 1), (.box 2, 1), (.lower, (233 / 30)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 9, (5 / 3)), (.box 2, 1), (.lower, (22 / 3)), (.zero [2, 2, 2, 2, 2, 2], (1 / 6)), (.zero [9, 9, 9, 9, 9], (1 / 3))])),
  (([0, 2, 9], 2), .split 0 (.dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.box 9, 1), (.box 2, 1), (.closure [9, 9], (1 / 2)), (.lower, (17 / 2)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 9, (5 / 3)), (.box 2, 1), (.lower, (22 / 3)), (.zero [2, 2, 2, 2, 2, 2], (1 / 6)), (.zero [9, 9, 9, 9, 9], (1 / 3))])),
  (([0, 3, 5], 0), .dual [(.shifted [3, 5, 5, 5, 5], (1 / 4)), (.box 5, 1), (.box 3, (1 / 4)), (.pair 0 3, 1), (.lower, (33 / 4))]),
  (([0, 3, 5, 8], 0), .dual [(.shifted [3, 3, 3, 3], (1 / 4)), (.shifted [5, 5, 5, 8], (1 / 4)), (.box 8, (1 / 4)), (.box 5, (3 / 4)), (.box 3, 1), (.pair 0 8, (3 / 4)), (.pair 0 5, (1 / 4)), (.lower, 7)]),
  (([0, 3, 7], 0), .split 0 (.dual [(.shifted [3, 3, 3, 3], (1 / 4)), (.pair 7 7, (1 / 2)), (.box 3, 1), (.lower, (17 / 2)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 7, 1), (.box 3, (15 / 2)), (.denseHalf 0, (3 / 2)), (.zero [3, 3, 3, 3], (11 / 6)), (.zero [3, 7, 7, 7, 7, 7, 7], (1 / 6))])),
  (([0, 3, 8], 0), .split 0 (.dual [(.shifted [3, 3, 3, 3], (1 / 4)), (.box 8, 1), (.box 3, 1), (.closure [8, 8], (1 / 2)), (.lower, (17 / 2)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 8, 1), (.box 3, (262 / 35)), (.denseHalf 0, (53 / 35)), (.zero [3, 3, 3, 3], (131 / 70)), (.zero [8, 8, 8, 8, 8, 8, 8], (1 / 7))])),
  (([0, 3, 8], 8), .dual [(.shifted [8, 8, 8, 8, 8], (1 / 5)), (.box 8, 1), (.pair 0 3, 1), (.lower, (43 / 5))]),
  (([0, 4, 7], 7), .dual [(.shifted [4, 4, 4, 4, 4], (1 / 5)), (.shifted [7, 7, 7, 7, 7, 7], (1 / 6)), (.box 7, 1), (.box 4, 1), (.pair 0 0, (1 / 2)), (.lower, (233 / 30))]),
  (([0, 4, 8], 8), .dual [(.shifted [8, 8, 8, 8, 8], (1 / 5)), (.box 8, 1), (.pair 4 4, (1 / 2)), (.pair 0 0, (1 / 2)), (.lower, (43 / 5))]),
  (([0, 5, 6], 5), .dual [(.shifted [6, 6, 6, 6], (1 / 4)), (.box 6, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.closure [5, 5], (1 / 2)), (.lower, (17 / 2))]),
  (([0, 5, 6, 10], 5), .dual [(.shifted [5, 10, 10, 10], (1 / 3)), (.shifted [6, 6, 6, 6], (1 / 4)), (.box 10, 1), (.box 6, 1), (.box 5, (1 / 3)), (.pair 0 5, (2 / 3)), (.pair 0 0, (1 / 6)), (.lower, (20 / 3))]),
  (([0, 5, 7], 5), .dual [(.shifted [5, 5, 7, 7], (1 / 2)), (.box 7, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.lower, (15 / 2))]),
  (([0, 5, 7], 7), .dual [(.shifted [5, 5, 5, 5], (1 / 4)), (.shifted [7, 7, 7, 7, 7, 7], (1 / 6)), (.box 7, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.lower, (23 / 3))]),
  (([0, 5, 7, 9], 5), .dual [(.shifted [5, 5, 7, 7], (1 / 2)), (.pair 9 9, (1 / 2)), (.box 7, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.lower, 7)]),
  (([0, 5, 8], 0), .dual [(.shifted [5, 5, 5, 8], (1 / 4)), (.box 8, (1 / 4)), (.box 5, (3 / 4)), (.pair 0 8, (3 / 4)), (.pair 0 5, (1 / 4)), (.lower, (17 / 2))]),
  (([0, 5, 9], 5), .dual [(.shifted [5, 5, 5, 9], (1 / 3)), (.box 9, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.closure [9, 9], (1 / 3)), (.lower, (49 / 6))]),
  (([0, 5, 10], 0), .split 0 (.dual [(.shifted [5, 10, 10, 10, 10], (1 / 3)), (.box 10, 1), (.box 5, 1), (.closure [5, 5], (1 / 3)), (.lower, (47 / 6)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 10, (7 / 4)), (.box 5, 1), (.closure [5, 5], (1 / 4)), (.lower, (29 / 4)), (.zero [5, 10, 10, 10, 10], (1 / 2))])),
  (([0, 5, 10], 5), .split 0 (.dual [(.shifted [5, 10, 10, 10], (3 / 7)), (.box 10, 1), (.box 5, 1), (.closure [5, 5], (2 / 7)), (.lower, (107 / 14)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 10, (7 / 4)), (.box 5, 1), (.lower, (29 / 4)), (.zero [5, 5, 5, 5, 5, 5, 5, 10], (1 / 12)), (.zero [5, 10, 10, 10, 10], (5 / 12))])),
  (([0, 6, 10], 10), .dual [(.shifted [6, 6, 6, 6, 6, 6], (1 / 9)), (.shifted [6, 10, 10, 10], (1 / 3)), (.box 10, 1), (.box 6, 1), (.pair 0 0, (1 / 2)), (.lower, (137 / 18))]),
  (([0, 7, 8], 7), .dual [(.shifted [7, 7, 7, 7, 7, 7], (1 / 9)), (.shifted [7, 8, 8, 8], (1 / 3)), (.box 8, 1), (.box 7, 1), (.pair 0 0, (1 / 2)), (.lower, (137 / 18))]),
  (([0, 7, 10], 0), .dual [(.shifted [7, 7, 10, 10], (1 / 4)), (.box 10, (1 / 2)), (.box 7, (1 / 2)), (.pair 0 10, (1 / 2)), (.pair 0 7, (1 / 2)), (.lower, (17 / 2))]),
  (([0, 8, 9], 0), .dual [(.shifted [8, 8, 9, 9], (1 / 4)), (.box 9, (1 / 2)), (.box 8, (1 / 2)), (.pair 0 9, (1 / 2)), (.pair 0 8, (1 / 2)), (.lower, (17 / 2))]),
  (([0, 8, 9, 10], 0), .dual [(.shifted [8, 8, 9, 9], (1 / 2)), (.box 9, 1), (.box 8, 1), (.pair 0 10, 1), (.lower, 7)]),
  (([0, 8, 10], 0), .dual [(.shifted [8, 8, 8, 10], (1 / 4)), (.box 10, (1 / 4)), (.box 8, (3 / 4)), (.pair 0 10, (3 / 4)), (.pair 0 8, (1 / 4)), (.lower, (17 / 2))]),
  (([0, 8, 10], 10), .dual [(.shifted [8, 8, 10, 10], (1 / 4)), (.box 10, (1 / 2)), (.box 8, (1 / 2)), (.pair 0 10, (1 / 2)), (.pair 0 8, (1 / 2)), (.lower, (17 / 2))]),
  (([0, 9, 10], 0), .split 0 (.split 9 (.split 10 (.dual [(.shifted [9, 9, 9, 9, 9], (1 / 5)), (.box 9, 1), (.lower, (43 / 5)), (.sparseHalf 0, (1 / 2)), (.sparseHalf 10, (1 / 2))]) (.dual [(.box 9, 2), (.sparseHalf 0, (1 / 2)), (.denseHalf 10, (15 / 2)), (.dense 10 [9, 10, 10, 10, 10, 10, 10, 10, 10], 2)])) (.dual [(.pair 9 10, 1), (.upper, (8321 / 2)), (.sparseHalf 0, (1 / 2)), (.denseHalf 9, 4170), (.dense 9 [9, 9, 9, 9, 9], 1668)])) (.dual [(.box 10, 1), (.box 9, 2), (.lower, 7), (.zero [9, 9, 9, 9, 9], (1 / 4)), (.zero [9, 9, 9, 10, 10, 10, 10], (1 / 4))])),
  (([0, 9, 10], 10), .split 0 (.dual [(.shifted [9, 9, 9, 9], (5 / 24)), (.shifted [9, 10, 10, 10, 10, 10, 10], (1 / 6)), (.box 10, 1), (.box 9, 1), (.lower, (31 / 4)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 10, 1), (.box 9, 2), (.lower, 7), (.zero [9, 9, 9, 9, 9], (3 / 8)), (.zero [9, 10, 10, 10, 10, 10, 10, 10, 10], (1 / 8))])),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- All trees for segment 1 at prime 11 pass. -/
theorem checked11_1 : entriesOK 11 segment11_1 entries11_1 = true := by
  decide +kernel

/-- The scaled affine mass bound for segment 1 at prime 11. -/
theorem bound11_1 {A : List ℕ} {r : ℕ} {s : ℝ} {m z : ℕ → ℝ}
    (he : Eligible 11 A r segment11_1.restricted)
    (hs : (segment11_1.lo : ℝ) ≤ s) (ht : s ≤ (segment11_1.hi : ℝ))
    (hp : Physical 11 A r s (segment11_1.top s) m z) :
    (A.map m).sum ≤ (segment11_1.slope : ℝ) * s + (segment11_1.intercept : ℝ) :=
  entriesOK_sound checked11_1 he hs ht hp

end Erdos361.Certificates.Band5Transport
