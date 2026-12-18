module

import all Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell02.Leaves1
import all Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell02.Leaves2
public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.Exact.FinalDonor14Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict left bounds for parameter four, cell 2 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

namespace FinalLeftFour2

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_1 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hc2 : 0 ≤ (-31 * a / 60 - w + 47 / 420))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_2 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hc2 : 0 ≤ (-31 * a / 60 - w + 47 / 420))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_3 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hc2 : 0 ≤ (-31 * a / 60 - w + 47 / 420))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_4 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hc2 : 0 ≤ (-31 * a / 60 - w + 47 / 420))
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_5 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hc2 : 0 ≤ (-31 * a / 60 - w + 47 / 420))
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_6 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hc2 : 0 ≤ (-31 * a / 60 - w + 47 / 420))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_7 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hc2 : (-31 * a / 60 - w + 47 / 420) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-1500 * p / 1003 + 300 * w / 1003 + 324925 / 3033072)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_7
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_8 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hc2 : (-31 * a / 60 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (2505109524057 * a / 972584672 - 24525034425 * p / 30393271 + 135267605225 * w /
      243146168 - 259590291825 / 972584672) +
      (24555427696 / 30393271) * max 0 (-9 * a / 8 - 5 * w / 16 + 1 / 8) +
      (24555427696 / 30393271) * max 0 (-49 * a / 16 + 2 / 7) +
      (2497015952 / 212752897) * max 0 (43 * a / 4 - 1) +
      (2497015952 / 212752897) * max 0 (-129 * a / 32 + 3 / 8) +
      (1) * max 0 (-47 * a / 32 - 9 * w / 8 + 47 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_8
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_9 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hc2 : (-31 * a / 60 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-3933640403906226241 * a / 5093954484817184 - 66080806554905 * p / 80928356711 +
      203699851767589235 * w / 636744310602148 + 44177044152804575 / 727707783545312) +
      (6346001311271478 / 159186077650537) * max 0 (-9 * a / 8 - 5 * w / 16 + 1 / 8) +
      (58535604235371 / 566498496977) * max 0 (43 * a / 4 - 1) +
      (58535604235371 / 566498496977) * max 0 (-129 * a / 32 + 3 / 8) +
      (8360875720941 / 161856713422) * max 0 (-47 * a / 12 - 3 * w + 47 / 84) +
      (8199019007519 / 161856713422) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_9
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_10 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hc2 : (-31 * a / 60 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-392660857291 * a / 482103136 - 12262648125 * p / 15065723 + 36938601605 * w /
      120525784 + 220983783541 / 3374721952) +
      (92799000 / 886219) * max 0 (43 * a / 4 - 1) +
      (92799000 / 886219) * max 0 (-129 * a / 32 + 3 / 8) +
      (1) * max 0 (-47 * a / 32 - 9 * w / 8 + 47 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_10
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_11 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hc2 : (-31 * a / 60 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (42329501737 * a / 28554176 - 730425595 * p / 892318 + 146085119 * w / 892318 -
      6971517137 / 49969808) +
      (731317913 / 892318) * max 0 (-49 * a / 16 + 2 / 7) +
      (3373098787 / 18738678) * max 0 (129 * a / 32 - 3 / 8) +
      (3373098787 / 18738678) * max 0 (-129 * a / 32 + 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_11
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_12 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hc2 : (-31 * a / 60 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (58621677765509 * a / 39280754464 - 1004333517905 * p / 1227523577 + 765498705439
      * w / 4910094308 - 9619942211611 / 68741320312) +
      (1005561041482 / 1227523577) * max 0 (-49 * a / 16 + 2 / 7) +
      (4506277562117 / 25777995117) * max 0 (129 * a / 32 - 3 / 8) +
      (4506277562117 / 25777995117) * max 0 (-129 * a / 32 + 3 / 8) +
      (23601797415 / 175360511) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_12
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_13 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : (-a - 20 * w / 29 + 4 / 29) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-186299109 * a / 66387032 - 2160596585 * p / 182564338 - w + 95822593303 /
      163577646848) +
      (1130696257 / 730257352) * max 0 (10 * a / 3 + 2 * w - 37 / 84) +
      (66612365 / 182564338) * max 0 (-65 * a / 12 + w + 37 / 84)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_13
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_14 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : (-a - 20 * w / 29 + 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (4526313913 * a / 7213080 - 420475 * p / 277 - 55339031 * w / 120218 - 52186539 /
      4808720) +
      (420752 / 277) * max 0 (9 * a / 8 + 5 * w / 16 - 1 / 8) +
      (420752 / 277) * max 0 (-49 * a / 16 + 2 / 7) +
      (266887498 / 300545) * max 0 (43 * a / 48 + 5 * w / 8 - 1 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_14
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_15 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : (-a - 20 * w / 29 + 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (4526313913 * a / 7213080 - 420475 * p / 277 - 55339031 * w / 120218 - 52186539 /
      4808720) +
      (420752 / 277) * max 0 (9 * a / 8 + 5 * w / 16 - 1 / 8) +
      (420752 / 277) * max 0 (-49 * a / 16 + 2 / 7) +
      (266887498 / 300545) * max 0 (43 * a / 48 + 5 * w / 8 - 1 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_15
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_16 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : (-a - 20 * w / 29 + 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-9163147361 * a / 2404360 - 420475 * p / 277 - 20732179 * w / 120218 + 1849191749
      / 4808720) +
      (420752 / 277) * max 0 (7 * a / 6 + w / 4 - 1 / 8) +
      (174111682 / 300545) * max 0 (43 * a / 48 + 5 * w / 8 - 1 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_16
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_17 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : (-a - 20 * w / 29 + 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-14093561488591 * a / 4959961824 - 80329306700 * p / 51666269 + 39630252755 * w /
      413330152 + 3209853853001 / 11573244256) +
      (40140457000 / 154998807) * max 0 (43 * a / 4 - 1) +
      (40140457000 / 154998807) * max 0 (-129 * a / 32 + 3 / 8) +
      (80380972969 / 51666269) * max 0 (55 * a / 96 + w / 4 - 47 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_17
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_18 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : (-a - 20 * w / 29 + 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-54717625 * a / 32988 - 4204690 * p / 2749 + 840938 * w / 2749 + 94439997 /
      615776)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_18
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_19 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (4 * a - 344770 * p / 29909 + 98863 * w / 29909 - 1696747 / 5024712) +
      (1) * max 0 (-14 * a - 2 * w + 121 / 84)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_19
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_20 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (2487255 * a / 1397 - 10085 * p / 11 + 15133 * w / 44 - 3975659 / 22352) +
      (111936 / 127) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_20
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_21 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-13909685 * a / 7986 - 10085 * p / 11 - 1949251 * w / 5324 + 88656695 / 447216) +
      (10096 / 11) * max 0 (29 * a / 96 + 5 * w / 8 - 47 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_21
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_22 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-16265367 * a / 17501 - 16230365 * p / 17501 + 12177149 * w / 35002 + 146633317 /
      1960112) +
      (148104 / 1591) * max 0 (-47 * a / 6 - 4 * w + 1) +
      (148104 / 1591) * max 0 (47 * a / 16 + 3 * w / 2 - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_22
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_23 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-16265367 * a / 17501 - 16230365 * p / 17501 + 12177149 * w / 35002 + 146633317 /
      1960112) +
      (148104 / 1591) * max 0 (-47 * a / 6 - 4 * w + 1) +
      (148104 / 1591) * max 0 (47 * a / 16 + 3 * w / 2 - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_23
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_24 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-16265367 * a / 17501 - 16230365 * p / 17501 + 12177149 * w / 35002 + 146633317 /
      1960112) +
      (148104 / 1591) * max 0 (-47 * a / 6 - 4 * w + 1) +
      (148104 / 1591) * max 0 (47 * a / 16 + 3 * w / 2 - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell02.left_four_leaf_24
  exact hbound.trans_lt hcost

end FinalLeftFour2

open FinalLeftFour2

theorem o2_left_four_cell_2 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 4 a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 1867 / 20000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) < 3 / 28 := by
  by_cases hcut0 : 0 ≤ (-a - w / 10 + 1 / 10)
  · by_cases hcut1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29)
    · by_cases hcut2 : 0 ≤ (-31 * a / 60 - w + 47 / 420)
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (3 * a) with hLthree3 | hDthree3
              · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                · exact left_four_leaf_6 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree4
                · exact left_four_leaf_5 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree3 hDthree4
              · exact left_four_leaf_4 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree2 hDthree3
            · exact left_four_leaf_3 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree1 hDthree2
          · exact left_four_leaf_2 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree0 hDthree1
        · exact left_four_leaf_1 rows hlo hhi gates hcut0 hcut1 hcut2 hDthree0
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (3 * a) with hLthree3 | hDthree3
              · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                · exact left_four_leaf_12 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hLthree4
                · exact left_four_leaf_11 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hLthree3 hDthree4
              · exact left_four_leaf_10 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                  hcut2)) hLthree2 hDthree3
            · exact left_four_leaf_9 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                hLthree1 hDthree2
          · exact left_four_leaf_8 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
              hLthree0 hDthree1
        · exact left_four_leaf_7 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
            hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact left_four_leaf_18 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree4
              · exact left_four_leaf_17 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree3 hDthree4
            · exact left_four_leaf_16 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                hLthree2 hDthree3
          · exact left_four_leaf_15 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
              hLthree1 hDthree2
        · exact left_four_leaf_14 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree0
            hDthree1
      · exact left_four_leaf_13 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hDthree0
  · rcases hsplit (2 * a) with hLthree0 | hDthree0
    · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
      · rcases hsplit (6 / 25) with hLthree2 | hDthree2
        · rcases hsplit (3 * a) with hLthree3 | hDthree3
          · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
            · exact left_four_leaf_24 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree4
            · exact left_four_leaf_23 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree3
                hDthree4
          · exact left_four_leaf_22 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree2
              hDthree3
        · exact left_four_leaf_21 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree1
            hDthree2
      · exact left_four_leaf_20 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree0 hDthree1
    · exact left_four_leaf_19 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hDthree0

end Erdos361.Reciprocal
