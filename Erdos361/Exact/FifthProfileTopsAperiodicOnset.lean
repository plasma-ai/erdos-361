module

public import Erdos361.Exact.FifthProfileTopsAperiodicDual
public import Erdos361.Certificates.LowBandsDense.Band5Onset

/-! # Strict onset certificates for the aperiodic fifth-band cases -/

@[expose] public section

namespace Erdos361.Reciprocal.FifthAperiodic

open Certificates.Band5Onset

/-- In these cases an extra split at half mass supplies a strict dual. -/
private def splits : List Entry := [
  ((17, 1, 0, 4369), some (.split 0 (.dual false 8 [(.sparseHalf 0, 8), (.box 4, 8), (.onset 4, 2), (.strip 8, 2), (.strip 12, 2), (.closure [4, 4], 1), (.shifted [4, 12, 12, 12, 12], 1), (.shifted [4, 4, 4, 8, 8, 8, 8, 8], 1)]) (.dual false 12 [(.box 4, 3), (.onset 4, 2), (.strip 8, 3), (.zero [4, 12, 12, 12, 12], 5), (.zero [4, 4, 4, 4, 12, 12, 12], 1), (.shifted [4, 8, 8, 8, 8, 8, 8], 1)]))),
  ((19, 1, 18, 393985), some (.split 0 (.dual false 4 [(.sparseHalf 0, 4), (.strip 8, 1), (.box 9, 4), (.strip 17, 1), (.box 18, 4), (.shifted [8, 8, 9, 18, 18, 18], 1), (.shifted [9, 9, 9, 17, 17, 18], 1)]) (.dual false 12 [(.strip 8, 3), (.box 9, 2), (.box 18, 6), (.shifted [8, 17, 17, 18], 6), (.shifted [9, 17, 17, 17], 2), (.zero [9, 17, 17, 17, 17], 4), (.zero [9, 9, 9, 17, 17, 18, 18, 18], 2)]))),
  ((19, 1, 0, 16913), some (.split 0 (.dual false 16 [(.sparseHalf 0, 16), (.strip 4, 4), (.box 9, 16), (.box 14, 16), (.onset 14, 4), (.closure [4, 14], 8), (.closure [9, 9], 8), (.closure [14, 14, 14, 14], 1)]) (.dual false 4 [(.zero [4, 4, 4, 9, 9, 9], 1), (.zero [4, 4, 4, 9, 14, 14, 14, 14], 1)]))),
  ((19, 1, 14, 16945), some (.split 14 (.dual false 16 [(.pair 0 5, 16), (.strip 4, 4), (.box 9, 16), (.sparseHalf 14, 16), (.closure [9, 9], 1), (.shifted [4, 4, 4, 9, 9], 2), (.shifted [4, 9, 9, 9, 9, 9], 2)]) (.dual false 2 [(.pair 0 5, 2), (.dense 14 [4, 4, 4, 9, 9, 14, 14], 1)]))),
  ((19, 1, 14, 16913), some (.split 0 (.dual false 16 [(.sparseHalf 0, 16), (.strip 4, 4), (.box 9, 16), (.box 14, 16), (.closure [9, 9], 3), (.closure [14, 14, 14, 14], 2), (.shifted [4, 4, 4, 4, 14], 2), (.shifted [9, 9, 9, 9, 9, 14, 14, 14], 2)]) (.dual false 4 [(.zero [4, 4, 4, 9, 9, 9], 1), (.zero [4, 4, 4, 9, 14, 14, 14, 14], 1)]))),
  ((31, 1, 0, 1879109633), some (.split 0 (.dual false 16 [(.sparseHalf 0, 16), (.strip 12, 4), (.strip 13, 4), (.box 14, 16), (.box 15, 16), (.onset 15, 14), (.strip 28, 4), (.strip 29, 4), (.box 30, 16), (.closure [13, 14], 8), (.closure [28, 30], 8), (.closure [29, 29], 4), (.closure [14, 14, 30], 4), (.closure [30, 30, 30, 30], 1), (.shifted [12, 12, 12, 12, 15], 2)]) (.dual false 4 [(.denseHalf 0, 18), (.box 15, 1), (.onset 15, 1), (.strip 29, 1), (.closure [29, 29], 1), (.zero [12, 12, 12, 12, 15], 3), (.zero [12, 12, 12, 13, 14], 4), (.zero [12, 12, 12, 28, 30], 4)]))),
  ((23, 1, 0, 287249), some (.split 0 (.dual false 220 [(.sparseHalf 0, 220), (.strip 4, 55), (.box 9, 220), (.onset 9, 127), (.strip 13, 55), (.strip 14, 55), (.box 18, 220), (.closure [4, 18], 110), (.closure [9, 13], 93), (.closure [18, 18], 31), (.shifted [14, 14, 14, 14, 14], 22), (.shifted [13, 13, 13, 18, 18, 18], 16)]) (.dual false 540 [(.denseHalf 0, 86), (.strip 4, 135), (.box 9, 90), (.onset 9, 90), (.zero [14, 14, 14, 14, 14], 108), (.shifted [4, 4, 4, 4, 4, 4], 45), (.zero [9, 9, 13, 13, 13, 13], 55), (.zero [9, 9, 9, 9, 13, 13, 13, 18], 20), (.zero [9, 9, 13, 13, 18, 18, 18, 18], 130)]))),
  ((37, 1, 5, 4433548321), some (.split 0 (.dual false 312 [(.sparseHalf 0, 312), (.box 5, 312), (.box 10, 312), (.strip 12, 78), (.strip 15, 78), (.strip 17, 78), (.box 22, 312), (.box 27, 312), (.box 32, 312), (.onset 32, 126), (.closure [5, 5], 20), (.closure [12, 32], 156), (.closure [17, 27], 156), (.closure [22, 22], 156), (.closure [27, 27, 27], 52), (.shifted [5, 5, 10, 15, 15, 15], 52), (.closure [32, 32, 32, 32, 32, 32], 5), (.shifted [5, 5, 5, 10, 10, 10, 10, 10], 56)]) (.dual false 6600 [(.denseHalf 0, 7680), (.zero [5, 10, 15, 15, 15, 15], 264), (.zero [12, 12, 17, 17, 22, 32], 1500), (.zero [10, 10, 10, 10, 10, 10, 15], 792), (.zero [5, 5, 5, 5, 10, 15, 15, 15], 1584), (.zero [12, 12, 12, 22, 32, 32, 32, 32], 475), (.zero [12, 17, 17, 22, 27, 27, 32, 32], 1425), (.zero [12, 17, 22, 27, 27, 27, 27, 27], 750), (.zero [22, 22, 22, 22, 22, 22, 22, 32], 350)]))),
  ((37, 1, 6, 71957745761), some (.split 0 (.dual false 16 [(.sparseHalf 0, 16), (.strip 5, 4), (.box 6, 16), (.onset 6, 11), (.box 12, 16), (.box 18, 16), (.box 24, 16), (.strip 30, 4), (.box 31, 16), (.strip 36, 4), (.closure [5, 6], 5), (.closure [12, 36], 7), (.closure [18, 30], 8), (.closure [24, 24], 8), (.closure [31, 31], 8), (.closure [12, 18, 18], 4), (.closure [12, 12, 12, 12], 1), (.shifted [5, 5, 5, 12, 36], 1)]) (.dual false 2976 [(.denseHalf 0, 704), (.box 6, 2976), (.onset 6, 1488), (.box 12, 744), (.box 18, 1488), (.strip 30, 744), (.strip 36, 744), (.closure [12, 36], 744), (.closure [18, 30], 1488), (.closure [6, 6, 36], 744), (.zero [5, 5, 5, 5, 18], 186), (.zero [31, 31, 31, 31, 31, 31], 496), (.zero [5, 5, 5, 12, 12, 12, 24], 522), (.zero [5, 5, 12, 12, 18, 18, 18, 24], 333), (.zero [18, 24, 24, 24, 24, 24, 24, 24], 303)]))),
  ((29, 1, 0, 135531013), some (.split 0 (.dual false 8 [(.sparseHalf 0, 8), (.box 2, 8), (.box 9, 8), (.onset 9, 2), (.box 11, 8), (.strip 18, 2), (.box 20, 8), (.strip 27, 2), (.closure [2, 20], 8), (.closure [9, 9], 2), (.closure [11, 11], 4), (.shifted [9, 27, 27, 27, 27], 1), (.shifted [9, 18, 18, 18, 18, 18, 18], 1)]) (.dual false 2496 [(.denseHalf 0, 828), (.box 9, 208), (.strip 18, 624), (.box 20, 416), (.onset 20, 416), (.zero [9, 27, 27, 27, 27], 240), (.zero [2, 2, 11, 11, 11, 11, 11], 208), (.zero [9, 9, 9, 9, 27, 27, 27], 512), (.shifted [9, 18, 18, 18, 18, 18, 18], 208), (.zero [2, 2, 2, 11, 11, 20, 20, 20], 689), (.zero [2, 11, 11, 11, 11, 11, 11, 20], 13)]))),
  ((37, 1, 0, 17735688481), some (.split 0 (.dual false 240 [(.sparseHalf 0, 240), (.strip 5, 60), (.box 8, 240), (.box 13, 240), (.box 16, 240), (.box 21, 240), (.strip 24, 60), (.box 29, 240), (.onset 29, 144), (.strip 34, 60), (.closure [5, 21], 120), (.closure [13, 13], 117), (.closure [16, 16], 105), (.closure [29, 34], 96), (.closure [21, 21, 21], 40), (.closure [8, 8, 8, 8], 60), (.shifted [13, 34, 34, 34, 34], 6), (.shifted [16, 24, 24, 24, 24], 30)]) (.dual false 19320 [(.denseHalf 0, 13620), (.strip 5, 4830), (.box 21, 5425), (.box 29, 13300), (.onset 29, 4830), (.closure [5, 21], 5425), (.closure [5, 29], 4235), (.closure [29, 34], 4235), (.zero [13, 34, 34, 34, 34], 315), (.zero [16, 24, 24, 24, 24], 2208), (.zero [8, 16, 16, 16, 16, 16, 24], 1656), (.zero [13, 21, 21, 29, 34, 34, 34], 6020), (.zero [8, 8, 8, 8, 16, 16, 24, 24], 4416), (.zero [13, 13, 13, 13, 13, 13, 13, 21], 1855)]))),
  ((37, 1, 0, 4433548321), some (.split 0 (.dual false 40 [(.sparseHalf 0, 40), (.box 5, 40), (.box 10, 40), (.strip 12, 10), (.strip 15, 10), (.strip 17, 10), (.box 22, 40), (.box 27, 40), (.box 32, 40), (.onset 32, 28), (.closure [5, 15], 20), (.closure [10, 10], 20), (.closure [12, 32], 12), (.closure [17, 27], 20), (.closure [22, 22], 20), (.closure [27, 27, 27], 6), (.closure [5, 5, 5, 5], 5), (.shifted [12, 12, 12, 12, 27], 2)]) (.dual false 1650 [(.denseHalf 0, 1920), (.zero [5, 10, 15, 15, 15, 15], 66), (.zero [10, 10, 10, 10, 10, 10, 15], 198), (.zero [12, 12, 17, 17, 27, 32, 32], 225), (.zero [12, 12, 22, 22, 22, 27, 32], 275), (.zero [12, 17, 17, 22, 27, 27, 27], 250), (.zero [5, 5, 5, 5, 10, 15, 15, 15], 396), (.zero [12, 12, 22, 22, 27, 27, 32, 32], 200), (.zero [17, 17, 17, 17, 22, 32, 32, 32], 175)]))),
  ((37, 1, 12, 71957745761), some (.split 0 (.dual false 736 [(.sparseHalf 0, 736), (.strip 5, 184), (.box 6, 736), (.onset 6, 128), (.box 12, 736), (.box 18, 736), (.box 24, 736), (.strip 30, 184), (.box 31, 736), (.strip 36, 184), (.closure [24, 24], 144), (.closure [31, 31], 368), (.closure [12, 12, 12, 12], 116), (.shifted [5, 5, 18, 18, 18, 24], 144), (.shifted [5, 6, 12, 30, 36, 36], 80), (.shifted [6, 18, 18, 24, 24, 36, 36], 104), (.closure [6, 6, 6, 6, 6, 6, 6, 6], 41), (.shifted [6, 12, 12, 18, 24, 30, 30, 30], 96)]) (.dual false 3588 [(.denseHalf 0, 1352), (.box 6, 2964), (.onset 6, 990), (.strip 30, 897), (.strip 36, 897), (.shifted [30, 30, 30, 36, 36], 33), (.zero [31, 31, 31, 31, 31, 31], 598), (.shifted [6, 6, 6, 36, 36, 36, 36], 432), (.shifted [6, 6, 30, 30, 30, 30, 30], 339), (.zero [5, 5, 5, 6, 6, 12, 12, 24], 312), (.zero [5, 5, 12, 12, 18, 18, 18, 24], 1170), (.zero [5, 12, 12, 24, 24, 24, 24, 24], 312), (.zero [18, 24, 24, 24, 24, 24, 24, 24], 78)]))),
  ((29, 1, 20, 135531013), some (.split 0 (.dual false 152 [(.sparseHalf 0, 152), (.box 2, 152), (.box 9, 152), (.box 11, 152), (.strip 18, 38), (.box 20, 152), (.onset 20, 20), (.strip 27, 38), (.closure [9, 27], 76), (.closure [18, 18], 38), (.closure [9, 9, 9, 9], 19), (.closure [20, 20, 20, 20], 27), (.shifted [2, 2, 2, 2, 11], 32), (.shifted [2, 11, 11, 11, 11, 11, 20], 24)]) (.dual false 1664 [(.denseHalf 0, 556), (.strip 18, 416), (.box 20, 416), (.onset 20, 416), (.closure [18, 18], 416), (.zero [9, 27, 27, 27, 27], 128), (.zero [2, 2, 2, 2, 2, 20], 104), (.zero [9, 9, 9, 9, 27, 27, 27], 384), (.zero [2, 2, 2, 11, 11, 20, 20, 20], 325), (.zero [2, 11, 11, 11, 11, 11, 11, 20], 169)]))),
  ((26, 2, 0, 17436705), some (.split 0 (.dual false 12 [(.sparseHalf 0, 12), (.box 5, 12), (.box 12, 12), (.strip 17, 3), (.box 19, 12), (.onset 19, 6), (.strip 24, 3), (.closure [5, 5], 6), (.closure [12, 24], 6), (.closure [17, 19], 6), (.closure [12, 12, 12], 2)]) (.dual false 110 [(.denseHalf 0, 40), (.zero [5, 5, 5, 5, 5, 5, 24], 4), (.zero [5, 5, 5, 12, 17, 17, 19], 18), (.zero [5, 12, 12, 12, 17, 24, 24], 7), (.zero [12, 17, 17, 19, 19, 24, 24], 21), (.zero [5, 12, 12, 17, 19, 19, 24, 24], 25)]))),
  ((26, 2, 19, 17436705), some (.split 0 (.dual false 12 [(.sparseHalf 0, 12), (.box 5, 12), (.box 12, 12), (.strip 17, 3), (.box 19, 12), (.strip 24, 3), (.closure [19, 19, 19, 19, 19, 19], 1), (.shifted [5, 5, 5, 12, 19, 24, 24], 3), (.shifted [5, 12, 12, 12, 17, 17, 19], 3)]) (.dual false 664 [(.box 19, 96), (.onset 19, 96), (.strip 24, 160), (.shifted [24, 24, 24, 24, 24], 64), (.zero [5, 5, 5, 12, 17, 17, 19], 72), (.zero [5, 5, 5, 5, 5, 17, 19, 19], 29), (.zero [5, 5, 5, 12, 12, 12, 12, 17], 77), (.zero [5, 5, 5, 12, 17, 19, 19, 24], 24), (.zero [12, 12, 17, 17, 17, 19, 19, 19], 130)]))),
  ((34, 2, 0, 2454192201), some (.split 0 (.dual false 12 [(.sparseHalf 0, 12), (.box 3, 12), (.box 6, 12), (.strip 19, 3), (.strip 22, 3), (.box 25, 12), (.box 28, 12), (.box 31, 12), (.onset 31, 6), (.closure [3, 6], 12), (.closure [19, 31], 6), (.closure [22, 28], 6), (.closure [25, 25], 6), (.closure [28, 28, 28], 2)]) (.dual false 220 [(.denseHalf 0, 190), (.zero [19, 19, 22, 22, 25, 31], 48), (.zero [19, 19, 25, 25, 25, 28, 31], 4), (.zero [3, 3, 3, 3, 6, 6, 6, 6], 55), (.zero [19, 19, 22, 22, 31, 31, 31, 31], 26), (.zero [19, 19, 22, 28, 28, 28, 31, 31], 32), (.zero [22, 25, 25, 25, 25, 28, 28, 28], 40)]))),
  ((34, 2, 3, 2454192201), some (.split 0 (.dual false 60 [(.sparseHalf 0, 60), (.box 3, 60), (.box 6, 60), (.strip 19, 15), (.strip 22, 15), (.box 25, 60), (.box 28, 60), (.box 31, 60), (.onset 31, 12), (.closure [3, 3], 12), (.closure [19, 31], 30), (.closure [22, 28], 21), (.closure [25, 25], 30), (.closure [22, 31, 31], 9), (.closure [28, 28, 28], 13), (.shifted [3, 3, 6, 6, 6, 6], 18)]) (.dual false 396 [(.denseHalf 0, 342), (.zero [19, 19, 22, 22, 28, 31, 31], 174), (.zero [19, 19, 25, 25, 25, 28, 31], 2), (.zero [22, 25, 25, 25, 25, 25, 25], 4), (.zero [3, 3, 3, 3, 6, 6, 6, 6], 99), (.zero [19, 22, 25, 28, 28, 28, 28, 28], 44), (.zero [25, 25, 25, 25, 25, 25, 25, 31], 46)]))),
  ((31, 1, 15, 1879109633), some (.split 0 (.dual false 128 [(.sparseHalf 0, 128), (.strip 12, 32), (.strip 13, 32), (.box 14, 128), (.box 15, 128), (.onset 15, 60), (.strip 28, 32), (.strip 29, 32), (.box 30, 128), (.closure [14, 15], 4), (.closure [14, 14, 15], 8), (.closure [30, 30, 30, 30], 32), (.shifted [12, 12, 14, 14, 14, 29], 36), (.shifted [13, 13, 15, 28, 28, 29], 32), (.closure [15, 15, 15, 15, 15, 15, 15, 15], 3)]) (.dual false 156 [(.denseHalf 0, 700), (.strip 13, 3), (.box 14, 12), (.box 15, 28), (.onset 15, 28), (.strip 29, 39), (.zero [12, 12, 12, 12, 15], 128), (.zero [12, 12, 12, 13, 14], 144), (.zero [12, 12, 12, 28, 30], 156), (.shifted [13, 13, 13, 29, 29, 29], 2), (.shifted [14, 29, 29, 29, 29, 29, 29], 12)]))),
  ((37, 1, 29, 17735688481), some (.split 0 (.dual false 48 [(.sparseHalf 0, 48), (.strip 5, 12), (.box 8, 48), (.box 13, 48), (.box 16, 48), (.box 21, 48), (.strip 24, 12), (.box 29, 48), (.onset 29, 33), (.strip 34, 12), (.closure [5, 21], 21), (.closure [8, 24], 24), (.closure [13, 13], 24), (.closure [16, 16], 24), (.closure [29, 34], 15), (.closure [21, 21, 21], 8), (.closure [8, 8, 8, 8], 6), (.shifted [5, 21, 34, 34, 34], 3)]) (.dual false 4200 [(.denseHalf 0, 3320), (.strip 5, 1050), (.box 29, 1120), (.onset 29, 637), (.closure [5, 29, 29], 35), (.shifted [5, 5, 5, 5, 5, 29], 413), (.zero [8, 8, 24, 24, 24, 24], 600), (.zero [8, 16, 16, 16, 16, 16, 24], 600), (.zero [8, 8, 8, 8, 16, 16, 24, 24], 600), (.zero [13, 13, 13, 13, 13, 21, 29, 34], 560), (.zero [13, 21, 21, 21, 21, 21, 34, 34], 560), (.zero [13, 21, 29, 29, 29, 34, 34, 34], 840)]))),
  ((37, 1, 32, 4433548321), some (.split 0 (.dual false 6840 [(.sparseHalf 0, 6840), (.box 5, 6840), (.box 10, 6840), (.strip 12, 1710), (.strip 15, 1710), (.strip 17, 1710), (.box 22, 6840), (.box 27, 6840), (.box 32, 6840), (.onset 32, 1620), (.closure [5, 15], 3420), (.closure [10, 10], 3420), (.closure [5, 5, 5, 5], 855), (.shifted [12, 12, 12, 12], 736), (.shifted [17, 17, 17, 17, 17], 684), (.closure [32, 32, 32, 32, 32], 664), (.shifted [12, 22, 27, 27, 27, 27, 27, 27], 1140), (.shifted [22, 22, 22, 22, 22, 22, 32, 32], 950)]) (.dual false 5280 [(.denseHalf 0, 4152), (.strip 17, 1320), (.box 32, 792), (.onset 32, 792), (.shifted [17, 17, 17, 17, 17], 528), (.zero [5, 5, 5, 15, 15, 15, 15], 1056), (.zero [12, 12, 22, 22, 22, 27, 32], 504), (.zero [5, 5, 5, 5, 10, 15, 15, 15], 352), (.zero [5, 10, 10, 10, 10, 10, 10, 10], 704), (.zero [12, 12, 12, 22, 32, 32, 32, 32], 489), (.zero [12, 12, 22, 27, 27, 27, 27, 32], 1194), (.zero [12, 22, 22, 22, 22, 22, 32, 32], 417)]))),
]

private def strictEntry : Entry → Bool
  | ((d, _, _, _), some tree) => strictTree d tree
  | (_, none) => false

private def covered (e : Entry) : Bool :=
  decide (e.1.1 < 16) || strictEntry e || (splits.map Prod.fst).contains e.1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem splits_checked : splits.all (fun e => entryOK e && strictEntry e) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem covered_checked : entries.all covered = true := by
  decide +kernel

private theorem entry_lt {d b r mask : ℕ} {a : ℝ} {m z : ℕ → ℝ} {tree : Option Tree}
    (hc : entryOK ((d, b, r, mask), tree) = true)
    (hlt : strictEntry ((d, b, r, mask), tree) = true)
    (hp : Physical d b r (labels d mask) a m z) :
    ((labels d mask).map m).sum < (d : ℝ) / 42 := by
  cases tree with
  | none => contradiction
  | some tree => exact strict_tree_sound (tree := tree) hc hlt hp (by simp) (by simp)

/-- Every surviving key with order at least sixteen has a strict dual. -/
theorem survivor_lt {d b r mask : ℕ} {a : ℝ} {m z : ℕ → ℝ} (hd : 16 ≤ d)
    (hm : (d, b, r, mask) ∈ survivors)
    (hp : Physical d b r (labels d mask) a m z) :
    ((labels d mask).map m).sum < (d : ℝ) / 42 := by
  rw [← checkedKeys] at hm
  obtain ⟨⟨key, tree⟩, he, hk⟩ := List.mem_map.mp hm
  change key = (d, b, r, mask) at hk
  subst key
  have hv := List.all_eq_true.mp covered_checked _ he
  simp only [covered, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hv
  rcases hv with (h | h) | h
  · exact (hd.not_gt h).elim
  · exact entry_lt (List.all_eq_true.mp checkedEntries _ he) h hp
  obtain ⟨⟨key, t⟩, ht, hk⟩ := List.mem_map.mp h
  change key = (d, b, r, mask) at hk
  subst key
  have hboth := List.all_eq_true.mp splits_checked _ ht
  simp only [Bool.and_eq_true] at hboth
  exact entry_lt hboth.1 hboth.2 hp

end Erdos361.Reciprocal.FifthAperiodic
