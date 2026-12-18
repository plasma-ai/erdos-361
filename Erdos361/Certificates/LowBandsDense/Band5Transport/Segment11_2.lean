module

public import Erdos361.Certificates.LowBandsDense.Band5Transport.Supports

/-! # Exact Band 5 transport duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Transport

/-- Cutoff segment 2 for prime 11. -/
def segment11_2 : Segment :=
  ⟨(4 / 21), (4 / 21), 0, (11 / 42), false⟩

/-- The support trees for segment 2 at prime 11. -/
def entries11_2 : List Entry := [
  (([0, 1, 2], 1), .dual [(.shifted [2, 2, 2, 2, 2], (1 / 5)), (.box 2, 1), (.pair 0 1, 1), (.upper, (12 / 5))]),
  (([0, 1, 2], 2), .dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.box 2, 1), (.pair 0 1, 1), (.upper, (5 / 2))]),
  (([0, 1, 2, 3], 1), .dual [(.shifted [2, 2, 3, 3], (1 / 2)), (.box 3, 1), (.box 2, 1), (.pair 0 1, 1), (.upper, 4)]),
  (([0, 1, 3], 1), .dual [(.shifted [1, 3, 3, 3], (1 / 3)), (.box 3, 1), (.box 1, (1 / 3)), (.pair 0 1, (2 / 3)), (.pair 0 0, (1 / 6)), (.upper, (17 / 6))]),
  (([0, 1, 4], 1), .dual [(.shifted [1, 1, 4, 4], (1 / 2)), (.box 4, 1), (.box 1, 1), (.pair 0 0, (1 / 2)), (.upper, (7 / 2))]),
  (([0, 1, 4, 8], 8), .dual [(.shifted [1, 1, 8, 8], (1 / 2)), (.box 8, 1), (.pair 4 4, (1 / 2)), (.box 1, 1), (.pair 0 0, (1 / 2)), (.upper, 4)]),
  (([0, 1, 6], 1), .dual [(.shifted [1, 1, 1, 1, 6], (1 / 4)), (.box 6, (1 / 4)), (.box 1, 1), (.pair 0 6, (3 / 4)), (.pair 0 0, (1 / 8)), (.upper, (21 / 8))]),
  (([0, 1, 8], 8), .dual [(.shifted [1, 1, 8, 8], (1 / 2)), (.box 8, 1), (.box 1, 1), (.pair 0 0, (1 / 2)), (.upper, (7 / 2))]),
  (([0, 2, 3], 0), .split 0 (.dual [(.shifted [2, 2, 2, 2, 2, 2], (1 / 6)), (.shifted [3, 3, 3, 3], (1 / 4)), (.box 3, 1), (.box 2, 1), (.upper, (10 / 3)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 3, (39990 / 11)), (.box 2, 1), (.upper, (300035 / 66)), (.denseHalf 0, (59963 / 66)), (.zero [2, 2, 2, 2, 2, 2], (1 / 6)), (.zero [3, 3, 3, 3], (19995 / 22))])),
  (([0, 2, 5], 2), .dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.shifted [5, 5, 5, 5, 5, 5], (1 / 6)), (.box 5, 1), (.box 2, 1), (.pair 0 0, (1 / 2)), (.upper, (10 / 3))]),
  (([0, 2, 7], 0), .dual [(.shifted [2, 7, 7, 7], (1 / 4)), (.box 7, (3 / 4)), (.box 2, (1 / 4)), (.pair 0 7, (1 / 4)), (.pair 0 2, (3 / 4)), (.upper, (5 / 2))]),
  (([0, 2, 7], 2), .dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.box 2, 1), (.pair 0 7, 1), (.upper, (5 / 2))]),
  (([0, 2, 7, 9], 2), .dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.shifted [7, 7, 7, 9], (1 / 3)), (.box 9, (1 / 3)), (.pair 9 9, (1 / 3)), (.box 7, 1), (.box 2, 1), (.pair 0 0, (1 / 2)), (.upper, (13 / 3))]),
  (([0, 2, 9], 0), .split 0 (.dual [(.shifted [2, 2, 2, 2, 2, 2], (1 / 6)), (.shifted [9, 9, 9, 9, 9], (1 / 5)), (.box 9, 1), (.box 2, 1), (.upper, (97 / 30)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 9, (5 / 3)), (.box 2, 1), (.upper, (11 / 3)), (.zero [2, 2, 2, 2, 2, 2], (1 / 6)), (.zero [9, 9, 9, 9, 9], (1 / 3))])),
  (([0, 2, 9], 2), .split 0 (.dual [(.shifted [2, 2, 2, 2], (1 / 4)), (.pair 9 9, (1 / 2)), (.box 2, 1), (.upper, (5 / 2)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 9, (5 / 3)), (.box 2, 1), (.upper, (11 / 3)), (.zero [2, 2, 2, 2, 2, 2], (1 / 6)), (.zero [9, 9, 9, 9, 9], (1 / 3))])),
  (([0, 3, 5], 0), .split 0 (.dual [(.shifted [3, 3, 3, 3], (3 / 16)), (.shifted [3, 5, 5, 5, 5], (1 / 4)), (.box 5, 1), (.box 3, 1), (.upper, (27 / 8)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 5, 1), (.box 3, (159959 / 44)), (.upper, (200023 / 44)), (.denseHalf 0, (9994 / 11)), (.zero [3, 3, 3, 3], (39987 / 44)), (.zero [3, 5, 5, 5, 5], (1 / 4))])),
  (([0, 3, 5, 8], 0), .dual [(.shifted [3, 3, 3, 3], (1 / 4)), (.shifted [5, 5, 5, 8], (1 / 4)), (.box 8, (1 / 4)), (.box 5, (3 / 4)), (.box 3, 1), (.pair 0 8, (3 / 4)), (.pair 0 5, (1 / 4)), (.upper, 4)]),
  (([0, 3, 7], 0), .split 0 (.dual [(.shifted [3, 3, 3, 3], (1 / 4)), (.pair 7 7, (1 / 2)), (.box 3, 1), (.upper, (5 / 2)), (.sparseHalf 0, (1 / 2))]) (.dual [(.pair 7 7, (1 / 2)), (.box 3, 3636), (.upper, 4546), (.denseHalf 0, (1817 / 2)), (.zero [3, 3, 3, 3], 909)])),
  (([0, 3, 8], 0), .split 0 (.dual [(.shifted [3, 3, 3, 3], (1 / 4)), (.pair 8 8, (1 / 2)), (.box 3, 1), (.upper, (5 / 2)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 8, 1), (.box 3, (279932 / 77)), (.upper, (700083 / 154)), (.denseHalf 0, (139911 / 154)), (.zero [3, 3, 3, 3], (69983 / 77)), (.zero [8, 8, 8, 8, 8, 8, 8], (1 / 7))])),
  (([0, 3, 8], 8), .dual [(.shifted [8, 8, 8, 8, 8], (1 / 5)), (.box 8, 1), (.pair 0 3, 1), (.upper, (12 / 5))]),
  (([0, 4, 7], 7), .dual [(.shifted [4, 4, 4, 4, 4], (1 / 5)), (.shifted [7, 7, 7, 7, 7, 7], (1 / 6)), (.box 7, 1), (.box 4, 1), (.pair 0 0, (1 / 2)), (.upper, (97 / 30))]),
  (([0, 4, 8], 8), .dual [(.shifted [8, 8, 8, 8, 8], (1 / 5)), (.box 8, 1), (.pair 4 4, (1 / 2)), (.pair 0 0, (1 / 2)), (.upper, (12 / 5))]),
  (([0, 5, 6], 5), .dual [(.shifted [6, 6, 6, 6], (1 / 4)), (.box 6, 1), (.pair 5 5, (1 / 2)), (.pair 0 0, (1 / 2)), (.upper, (5 / 2))]),
  (([0, 5, 6, 10], 5), .dual [(.shifted [5, 10, 10, 10], (1 / 3)), (.shifted [6, 6, 6, 6], (1 / 4)), (.box 10, 1), (.box 6, 1), (.box 5, (1 / 3)), (.pair 0 5, (2 / 3)), (.pair 0 0, (1 / 6)), (.upper, (13 / 3))]),
  (([0, 5, 7], 5), .dual [(.shifted [5, 5, 7, 7], (1 / 2)), (.box 7, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.upper, (7 / 2))]),
  (([0, 5, 7], 7), .dual [(.shifted [5, 5, 5, 5], (1 / 4)), (.shifted [7, 7, 7, 7, 7, 7], (1 / 6)), (.box 7, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.upper, (10 / 3))]),
  (([0, 5, 7, 9], 5), .dual [(.shifted [5, 5, 7, 7], (1 / 2)), (.pair 9 9, (1 / 2)), (.box 7, 1), (.box 5, 1), (.pair 0 0, (1 / 2)), (.upper, 4)]),
  (([0, 5, 8], 0), .dual [(.shifted [5, 5, 5, 8], (1 / 4)), (.box 8, (1 / 4)), (.box 5, (3 / 4)), (.pair 0 8, (3 / 4)), (.pair 0 5, (1 / 4)), (.upper, (5 / 2))]),
  (([0, 5, 9], 5), .dual [(.shifted [5, 5, 5, 9], (1 / 3)), (.box 9, (1 / 3)), (.pair 9 9, (1 / 3)), (.box 5, 1), (.pair 0 0, (1 / 2)), (.upper, (17 / 6))]),
  (([0, 5, 10], 0), .split 0 (.split 5 (.dual [(.shifted [5, 10, 10, 10, 10], (1 / 4)), (.box 10, 1), (.box 5, (1 / 4)), (.upper, (21 / 8)), (.sparseHalf 0, (1 / 2)), (.sparseHalf 5, (3 / 8))]) (.dual [(.box 10, (29997 / 10)), (.upper, (90011 / 20)), (.sparseHalf 0, (1 / 2)), (.denseHalf 5, (29987 / 20)), (.dense 5 [5, 5, 5, 10, 10, 10], (9999 / 10))])) (.dual [(.box 10, (7 / 4)), (.box 5, 1), (.upper, (15 / 4)), (.zero [5, 5, 5, 5, 5, 5, 5, 10], (1 / 12)), (.zero [5, 10, 10, 10, 10], (5 / 12))])),
  (([0, 5, 10], 5), .split 0 (.dual [(.shifted [5, 10, 10, 10], (3 / 7)), (.box 10, 1), (.box 5, 1), (.closure [5, 5], (2 / 7)), (.upper, (47 / 14)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 10, (7 / 4)), (.box 5, 1), (.upper, (15 / 4)), (.zero [5, 5, 5, 5, 5, 5, 5, 10], (1 / 12)), (.zero [5, 10, 10, 10, 10], (5 / 12))])),
  (([0, 6, 10], 10), .dual [(.shifted [6, 6, 6, 6, 6, 6], (1 / 9)), (.shifted [6, 10, 10, 10], (1 / 3)), (.box 10, 1), (.box 6, 1), (.pair 0 0, (1 / 2)), (.upper, (61 / 18))]),
  (([0, 7, 8], 7), .dual [(.shifted [7, 7, 7, 7, 7, 7], (1 / 9)), (.shifted [7, 8, 8, 8], (1 / 3)), (.box 8, 1), (.box 7, 1), (.pair 0 0, (1 / 2)), (.upper, (61 / 18))]),
  (([0, 7, 10], 0), .dual [(.shifted [7, 7, 10, 10], (1 / 4)), (.box 10, (1 / 2)), (.box 7, (1 / 2)), (.pair 0 10, (1 / 2)), (.pair 0 7, (1 / 2)), (.upper, (5 / 2))]),
  (([0, 8, 9], 0), .dual [(.shifted [8, 8, 9, 9], (1 / 4)), (.box 9, (1 / 2)), (.box 8, (1 / 2)), (.pair 0 9, (1 / 2)), (.pair 0 8, (1 / 2)), (.upper, (5 / 2))]),
  (([0, 8, 9, 10], 0), .dual [(.shifted [8, 8, 9, 9], (1 / 2)), (.box 9, 1), (.box 8, 1), (.pair 0 10, 1), (.upper, 4)]),
  (([0, 8, 10], 0), .dual [(.shifted [8, 8, 8, 10], (1 / 4)), (.box 10, (1 / 4)), (.box 8, (3 / 4)), (.pair 0 10, (3 / 4)), (.pair 0 8, (1 / 4)), (.upper, (5 / 2))]),
  (([0, 8, 10], 10), .dual [(.shifted [8, 8, 10, 10], (1 / 4)), (.box 10, (1 / 2)), (.box 8, (1 / 2)), (.pair 0 10, (1 / 2)), (.pair 0 8, (1 / 2)), (.upper, (5 / 2))]),
  (([0, 9, 10], 0), .split 0 (.split 9 (.split 10 (.dual [(.shifted [9, 9, 9, 9, 9], (1 / 5)), (.box 9, 1), (.upper, (12 / 5)), (.sparseHalf 0, (1 / 2)), (.sparseHalf 10, (1 / 2))]) (.dual [(.box 9, 2727), (.upper, 4546), (.sparseHalf 0, (1 / 2)), (.denseHalf 10, (3635 / 2)), (.dense 10 [9, 9, 9, 10, 10, 10, 10], 909)])) (.dual [(.pair 9 10, 1), (.upper, (50003 / 12)), (.sparseHalf 0, (1 / 2)), (.denseHalf 9, (49985 / 12)), (.dense 9 [9, 9, 9, 9, 9], (9997 / 6))])) (.dual [(.box 10, 1), (.box 9, 2), (.upper, 4), (.zero [9, 9, 9, 9, 9], (1 / 3)), (.zero [9, 9, 10, 10, 10, 10, 10, 10], (1 / 6))])),
  (([0, 9, 10], 10), .split 0 (.dual [(.shifted [9, 9, 9, 9], (5 / 24)), (.shifted [9, 10, 10, 10, 10, 10, 10], (1 / 6)), (.box 10, 1), (.box 9, 1), (.upper, (13 / 4)), (.sparseHalf 0, (1 / 2))]) (.dual [(.box 10, 1), (.box 9, 2), (.upper, 4), (.zero [9, 9, 9, 9, 9], (1 / 3)), (.zero [9, 9, 10, 10, 10, 10, 10, 10], (1 / 6))])),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- All trees for segment 2 at prime 11 pass. -/
theorem checked11_2 : entriesOK 11 segment11_2 entries11_2 = true := by
  decide +kernel

/-- The scaled affine mass bound for segment 2 at prime 11. -/
theorem bound11_2 {A : List ℕ} {r : ℕ} {s : ℝ} {m z : ℕ → ℝ}
    (he : Eligible 11 A r segment11_2.restricted)
    (hs : (segment11_2.lo : ℝ) ≤ s) (ht : s ≤ (segment11_2.hi : ℝ))
    (hp : Physical 11 A r s (segment11_2.top s) m z) :
    (A.map m).sum ≤ (segment11_2.slope : ℝ) * s + (segment11_2.intercept : ℝ) :=
  entriesOK_sound checked11_2 he hs ht hp

end Erdos361.Certificates.Band5Transport
