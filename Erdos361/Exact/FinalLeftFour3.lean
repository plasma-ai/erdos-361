module

import all Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell03.Leaves1
import all Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell03.Leaves2
import all Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell03.Leaves3
public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.Exact.FinalDonor14Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict left bounds for parameter four, cell 3 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

namespace FinalLeftFour3

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-107279 * a / 48384 - 50 * p / 9 + 22131 / 57344) +
      (5 / 9) * max 0 (10 * a / 3 + 2 * w - 37 / 84) +
      (94987 / 516096) * max 0 (32 * a / 3 - 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_1
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-347527267206831 * a / 358670139296 - 7371207880420 * p / 11208441853 -
      44283289491785 * w / 89667534824 + 163079609382019 / 1255345487536) +
      (7382416322273 / 11208441853) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224) +
      (46270200000 / 1601205979) * max 0 (95 * a / 32 + 3 * w / 2 - 3 / 8) +
      (46270200000 / 1601205979) * max 0 (-95 * a / 12 - 4 * w + 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_2
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-347527267206831 * a / 358670139296 - 7371207880420 * p / 11208441853 -
      44283289491785 * w / 89667534824 + 163079609382019 / 1255345487536) +
      (7382416322273 / 11208441853) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224) +
      (46270200000 / 1601205979) * max 0 (95 * a / 32 + 3 * w / 2 - 3 / 8) +
      (46270200000 / 1601205979) * max 0 (-95 * a / 12 - 4 * w + 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_3
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-4249572427 * a / 2709536 - 53724532 * p / 84673 - 322770557 * w / 677384 +
      1749180191 / 9483376) +
      (53809205 / 84673) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224) +
      (31480432 / 423365) * max 0 (95 * a / 12 + 4 * w - 1) +
      (31480432 / 423365) * max 0 (-95 * a / 32 - 3 * w / 2 + 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_4
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-2196795338890108967 * a / 1769237859279328 - 36362171034670230 * p /
      55288683102479 - 291284389059079193 * w / 442309464819832 + 6168158000239659421 /
      37153995044865888) +
      (36417459717772709 / 55288683102479) * max 0 (5 * a / 12 + w / 4 - 37 / 672) +
      (36417459717772709 / 55288683102479) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224) +
      (1550231763080000 / 55288683102479) * max 0 (95 * a / 32 + 3 * w / 2 - 3 / 8) +
      (1550231763080000 / 55288683102479) * max 0 (-95 * a / 12 - 4 * w + 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_5
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-4249572427 * a / 2709536 - 53724532 * p / 84673 - 322770557 * w / 677384 +
      1749180191 / 9483376) +
      (53809205 / 84673) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224) +
      (11805162 / 423365) * max 0 (95 * a / 12 + 4 * w - 1) +
      (11805162 / 423365) * max 0 (-95 * a / 12 - 4 * w + 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_6
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_7 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : 0 ≤ (13 * a / 16 + w - 47 / 336))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-1195177 * a / 13965120 - 5027549 * p / 310336 + 7399647 * w / 3103360 +
      690612817 / 4170915840) +
      (180553 / 358080) * max 0 (-20 * a / 3 - 4 * w + 37 / 42) +
      (159371 / 4655040) * max 0 (79 * a / 12 + 6 * w - 1) +
      (73343431 / 18620160) * max 0 (10 * a / 3 + 2 * w - 37 / 84)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_7
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_8 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : 0 ≤ (13 * a / 16 + w - 47 / 336))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-7943051 * a / 3447322 - 3204585095 * p / 5170983 + 841317607 * w / 6894644 -
      481754563 / 868725144) +
      (1528844525 / 15512949) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_8
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_9 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : 0 ≤ (13 * a / 16 + w - 47 / 336))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-68526299156773229 * a / 108531964904250 - 448642403628204 * p / 723546432695 +
      94052457516797 * w / 2894185730780 + 258995789719460209 / 4051860023092000) +
      (449365950060899 / 723546432695) * max 0 (7 * a / 6 + w / 4 - 1 / 8) +
      (5821879588000 / 144709286539) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_9
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_10 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : 0 ≤ (13 * a / 16 + w - 47 / 336))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-14064960633179 * a / 857981132970 - 111892380 * p / 188207 + 274132042061 * w /
      8799806492 + 14351562835704343 / 2402347172316000) +
      (112080587 / 188207) * max 0 (7 * a / 6 + w / 4 - 1 / 8) +
      (2282354635761172 / 3860915098365) * max 0 (-9 * a / 4 + 1179 / 5600) +
      (84893983216 / 2199951623) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_10
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_11 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : 0 ≤ (13 * a / 16 + w - 47 / 336))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-8797621897355997 * a / 6018191157700 - 38112231228423 * p / 60181911577 -
      38112231228423 * w / 481455292616 + 50140676321162393 / 337018704831200) +
      (652592233362697 / 5897827334546) * max 0 (28 * a / 3 + 2 * w - 1) +
      (3088304254357303 / 5897827334546) * max 0 (7 * a / 6 + w / 4 - 1 / 8) +
      (38172413140000 / 60181911577) * max 0 (5 * a / 12 + w / 4 - 37 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_11
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_12 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : 0 ≤ (13 * a / 16 + w - 47 / 336))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-1779976986733 * a / 1316895450 - 111892380 * p / 188207 + 95231909281 * w /
      2984963020 + 109376566738769 / 835789645600) +
      (112080587 / 188207) * max 0 (7 * a / 6 + w / 4 - 1 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_12
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_13 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : (13 * a / 16 + w - 47 / 336) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-1519 * a / 888 - 105 * p / 37 + 621 / 2072)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_13
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_14 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : (13 * a / 16 + w - 47 / 336) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-521011 * a / 208 - 104015 * p / 208 + 312877 * w / 1664 + 5316309 / 23296) +
      (104223 / 208) * max 0 (4 * a - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_14
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_15 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : (13 * a / 16 + w - 47 / 336) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (10834762725 * a / 59462008 - 6988049605 * p / 14865502 + 3219669221 * w /
      14865502 - 21471355623 / 832468112) +
      (946748589 / 14865502) * max 0 (-4 * a + 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_15
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_16 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : (13 * a / 16 + w - 47 / 336) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-521011 * a / 208 - 104015 * p / 208 + 312877 * w / 1664 + 5316309 / 23296) +
      (104223 / 208) * max 0 (4 * a - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_16
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_17 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : (13 * a / 16 + w - 47 / 336) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-521011 * a / 208 - 104015 * p / 208 + 312877 * w / 1664 + 5316309 / 23296) +
      (104223 / 208) * max 0 (4 * a - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_17
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_18 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : (13 * a / 16 + w - 47 / 336) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-521011 * a / 208 - 104015 * p / 208 + 312877 * w / 1664 + 5316309 / 23296) +
      (104223 / 208) * max 0 (4 * a - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_18
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_19 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : (a + 5 * w / 6 - 37 / 252) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-26915 * a / 16248 - 6845 * p / 6093 + 1369 * w / 6093 + 265259 / 1023624)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_19
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_20 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : (a + 5 * w / 6 - 37 / 252) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-83973507 * a / 148094 - 41949730 * p / 74047 + 63072689 * w / 296188 + 757094409
      / 16586528)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_20
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_21 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : (a + 5 * w / 6 - 37 / 252) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (1280906909 * a / 1925222 - 41949730 * p / 74047 + 63072689 * w / 296188 -
      15022227683 / 215624864) +
      (4745125000 / 8663499) * max 0 (-9 * a / 4 + 1179 / 5600)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_21
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_22 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : (a + 5 * w / 6 - 37 / 252) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21122959 * a / 222141 - 41949730 * p / 74047 + 52548233 * w / 148094 - 419571347
      / 16586528) +
      (42023777 / 74047) * max 0 (-7 * a / 6 - w / 4 + 1 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_22
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_23 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : (a + 5 * w / 6 - 37 / 252) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-10877311 * a / 444282 - 41949730 * p / 74047 + 75583561 * w / 296188 - 128377351
      / 16586528) +
      (42023777 / 74047) * max 0 (-7 * a / 6 - w / 4 + 1 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_23
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_24 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : (a + 5 * w / 6 - 37 / 252) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-15284375 * a / 14521 - 8390770 * p / 14521 + 1678154 * w / 14521 + 316698195 /
      3252704) +
      (3761736961 / 27343043) * max 0 (28 * a / 3 + 2 * w - 1) +
      (565601774 / 2103311) * max 0 (7 * a / 6 + w / 4 - 1 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_24
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_25 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : (-a / 2 - w + 47 / 420) ≤ 0)
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (192158750 * a / 34431 - 269078595 * p / 11477 + 53815719 * w / 11477 - 2023262153
      / 3856272) +
      (67272518 / 11477) * max 0 (-17 * a / 12 + 2 * w)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_25
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_26 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : (-a / 2 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-528355 * a / 946276 - 167969260 * p / 236569 + 436956645 * w / 1892552 -
      357751025 / 52991456) +
      (168205829 / 236569) * max 0 (-5 * a / 4 - w / 8 + 1 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_26
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_27 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : (-a / 2 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-2662574047 * a / 3196622 - 21868535275 * p / 30367909 + 23087789687 * w /
      121471636 + 13210644347 / 179010832) +
      (196244262 / 1598311) * max 0 (10 * a + w - 1) +
      (196244262 / 1598311) * max 0 (-15 * a / 4 - 3 * w / 8 + 3 / 8) +
      (1) * max 0 (-4 * a + 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_27
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_28 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : (-a / 2 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (987483185 * a / 2998224 - 67459755 * p / 83284 + 202712401 * w / 666272 -
      6900347795 / 167900544) +
      (94776793 / 249852) * max 0 (-15 * a / 4 - 3 * w / 8 + 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_28
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_29 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : (-a / 2 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (3747200985596 * a / 10845437463 - 864352939025 * p / 1205048607 + 808278451697 *
      w / 3615145821 - 477651033451 / 12394785672) +
      (865557987632 / 1205048607) * max 0 (-5 * a / 4 - w / 8 + 1 / 8) +
      (199308423680 / 401682869) * max 0 (-17 * a / 96 + w / 4) +
      (336531757589 / 10845437463) * max 0 (-4 * a + 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_29
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_30 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : (-a / 2 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-403418469 * a / 564218 - 201568180 * p / 282109 + 75729122 * w / 282109 +
      3635844183 / 63192416) +
      (11805162 / 282109) * max 0 (103 * a / 32 + 9 * w / 8 - 3 / 8) +
      (11805162 / 282109) * max 0 (-103 * a / 12 - 3 * w + 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_30
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_31 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : (-a - 30 * w / 43 + 6 / 43) ≤ 0)
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (193841082889 * a / 269355768 - 1345712925 * p / 190223 - 11951253087 * w /
      22446314 + 224887819493 / 3770980752) +
      (336475787 / 190223) * max 0 (-10 * a - w + 1) +
      (336475787 / 190223) * max 0 (-17 * a / 12 + 2 * w)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_31
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_32 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : (-a - 30 * w / 43 + 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-3195475623 * a / 870256 - 167988265 * p / 217564 + w / 8 + 8579476317 /
      24367168) +
      (168205829 / 217564) * max 0 (15 * a / 4 + 3 * w / 8 - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_32
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_33 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : (-a - 30 * w / 43 + 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-3858518954883 * a / 1113057424 - 167988265 * p / 217564 + 114525447823 * w /
      2226114848 + 20537251822793 / 62331215744) +
      (38082394489 / 834793068) * max 0 (-9 * a / 4 + 1179 / 5600) +
      (168205829 / 217564) * max 0 (15 * a / 4 + 3 * w / 8 - 3 / 8) +
      (38082394489 / 834793068) * max 0 (-9 * a / 4 - 9 * w / 8 + 57 / 200)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_33
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_34 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : (-a - 30 * w / 43 + 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-2036548840731 * a / 1113057424 - 167988265 * p / 217564 + 114525447823 * w /
      2226114848 + 274753210615913 / 1558280393600) +
      (168205829 / 217564) * max 0 (-9 * a / 4 + 1179 / 5600) +
      (168205829 / 217564) * max 0 (15 * a / 4 + 3 * w / 8 - 3 / 8) +
      (38082394489 / 834793068) * max 0 (-9 * a / 4 - 9 * w / 8 + 57 / 200)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_34
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_35 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : (-a - 30 * w / 43 + 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-37501199195 * a / 17401344 - 168024565 * p / 181264 - 168115197 * w / 725056 +
      9252951971 / 40603136) +
      (168205829 / 181264) * max 0 (-17 * a / 96 + w / 4)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_35
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_36 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : (-a - 30 * w / 43 + 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-73831915859 * a / 20886144 - 167988265 * p / 217564 - 168097047 * w / 870256 +
      8579476317 / 24367168) +
      (168205829 / 217564) * max 0 (-17 * a / 96 + w / 4) +
      (168205829 / 217564) * max 0 (15 * a / 4 + 3 * w / 8 - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_36
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_37 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-29 * a / 60 - w + 47 / 420) ≤ 0)
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-1143740000 * a / 43833 - 269191405 * p / 14611 + 53838281 * w / 14611 +
      2988411787 / 1227324)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_37
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_38 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-29 * a / 60 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-7155000 * a / 5269 - 4201075 * p / 5269 + 840215 * w / 5269 + 9285007 / 73766)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_38
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_39 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-29 * a / 60 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-7155000 * a / 5269 - 4201075 * p / 5269 + 840215 * w / 5269 + 9285007 / 73766)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_39
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_40 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-29 * a / 60 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-7155000 * a / 5269 - 4201075 * p / 5269 + 840215 * w / 5269 + 9285007 / 73766)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_40
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_41 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-29 * a / 60 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-7155000 * a / 5269 - 4201075 * p / 5269 + 840215 * w / 5269 + 9285007 / 73766)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_41
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_42 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-29 * a / 60 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-8407419 * a / 10538 - 4201075 * p / 5269 + 12624301 * w / 42152 + 75761613 /
      1180256)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell03.left_four_leaf_42
  exact hbound.trans_lt hcost

end FinalLeftFour3

open FinalLeftFour3

theorem o2_left_four_cell_3 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 4 a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) < 3 / 28 := by
  by_cases hcut0 : 0 ≤ (-29 * a / 60 - w + 47 / 420)
  · by_cases hcut1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43)
    · by_cases hcut2 : 0 ≤ (-a / 2 - w + 47 / 420)
      · by_cases hcut3 : 0 ≤ (a + 20 * w / 29 - 4 / 29)
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
            · rcases hsplit (6 / 25) with hLthree2 | hDthree2
              · rcases hsplit (3 * a) with hLthree3 | hDthree3
                · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                  · exact left_four_leaf_6 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree4
                  · exact left_four_leaf_5 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree3
                      hDthree4
                · exact left_four_leaf_4 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree2
                    hDthree3
              · exact left_four_leaf_3 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree1 hDthree2
            · exact left_four_leaf_2 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree0 hDthree1
          · exact left_four_leaf_1 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hDthree0
        · by_cases hcut4 : 0 ≤ (a + 5 * w / 6 - 37 / 252)
          · by_cases hcut5 : 0 ≤ (13 * a / 16 + w - 47 / 336)
            · rcases hsplit (2 * a) with hLthree0 | hDthree0
              · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                  · rcases hsplit (3 * a) with hLthree3 | hDthree3
                    · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                      · exact left_four_leaf_12 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                          (lt_of_not_ge hcut3)) hcut4 hcut5 hLthree4
                      · exact left_four_leaf_11 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                          (lt_of_not_ge hcut3)) hcut4 hcut5 hLthree3 hDthree4
                    · exact left_four_leaf_10 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                        (lt_of_not_ge hcut3)) hcut4 hcut5 hLthree2 hDthree3
                  · exact left_four_leaf_9 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                      (lt_of_not_ge hcut3)) hcut4 hcut5 hLthree1 hDthree2
                · exact left_four_leaf_8 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                    (lt_of_not_ge hcut3)) hcut4 hcut5 hLthree0 hDthree1
              · exact left_four_leaf_7 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
                  hcut3)) hcut4 hcut5 hDthree0
            · rcases hsplit (2 * a) with hLthree0 | hDthree0
              · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                  · rcases hsplit (3 * a) with hLthree3 | hDthree3
                    · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                      · exact left_four_leaf_18 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                          (lt_of_not_ge hcut3)) hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree4
                      · exact left_four_leaf_17 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                          (lt_of_not_ge hcut3)) hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree3
                          hDthree4
                    · exact left_four_leaf_16 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                        (lt_of_not_ge hcut3)) hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree2
                        hDthree3
                  · exact left_four_leaf_15 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                      (lt_of_not_ge hcut3)) hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree1 hDthree2
                · exact left_four_leaf_14 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                    (lt_of_not_ge hcut3)) hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree0 hDthree1
              · exact left_four_leaf_13 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
                  hcut3)) hcut4 (le_of_lt (lt_of_not_ge hcut5)) hDthree0
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
              · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                · rcases hsplit (3 * a) with hLthree3 | hDthree3
                  · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                    · exact left_four_leaf_24 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                        (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree4
                    · exact left_four_leaf_23 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                        (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree3 hDthree4
                  · exact left_four_leaf_22 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                      (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree2 hDthree3
                · exact left_four_leaf_21 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                    (lt_of_not_ge hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree1 hDthree2
              · exact left_four_leaf_20 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
                  hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hLthree0 hDthree1
            · exact left_four_leaf_19 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
                hcut3)) (le_of_lt (lt_of_not_ge hcut4)) hDthree0
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (3 * a) with hLthree3 | hDthree3
              · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                · exact left_four_leaf_30 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hLthree4
                · exact left_four_leaf_29 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hLthree3 hDthree4
              · exact left_four_leaf_28 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                  hcut2)) hLthree2 hDthree3
            · exact left_four_leaf_27 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                hLthree1 hDthree2
          · exact left_four_leaf_26 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
              hLthree0 hDthree1
        · exact left_four_leaf_25 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
            hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact left_four_leaf_36 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree4
              · exact left_four_leaf_35 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree3 hDthree4
            · exact left_four_leaf_34 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                hLthree2 hDthree3
          · exact left_four_leaf_33 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
              hLthree1 hDthree2
        · exact left_four_leaf_32 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree0
            hDthree1
      · exact left_four_leaf_31 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hDthree0
  · rcases hsplit (2 * a) with hLthree0 | hDthree0
    · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
      · rcases hsplit (6 / 25) with hLthree2 | hDthree2
        · rcases hsplit (3 * a) with hLthree3 | hDthree3
          · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
            · exact left_four_leaf_42 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree4
            · exact left_four_leaf_41 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree3
                hDthree4
          · exact left_four_leaf_40 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree2
              hDthree3
        · exact left_four_leaf_39 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree1
            hDthree2
      · exact left_four_leaf_38 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree0 hDthree1
    · exact left_four_leaf_37 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hDthree0

end Erdos361.Reciprocal
