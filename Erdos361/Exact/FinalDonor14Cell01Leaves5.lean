module

import all Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell01.Leaves5
import Erdos361.Exact.FinalDonor14Bound
public import Erdos361.UpperBound.Rows.Row6.O2MiddleRows
import Erdos361.UpperBound.Rows.Row6.O2UpperRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict O2 word certificates for the parameter-four donor -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

namespace O2MiddleCertificatesCell01

set_option maxHeartbeats 4000000 in
theorem middle_leaf_42 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : (-13 * a / 24 + w) ≤ 0)
    (_hc6 : (a + 24 * w / 43 - 37 / 301) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (76439815171 * a / 507364236 - 89395526521 * p / 42280353 + 18782281057 * w /
    42280353 - 23636402645 / 1775774826) +
      (4923583504 / 126841059) * max 0 (3 * a / 8 - 3 * w / 4) +
      (1165229995 / 126841059) * max 0 (-53 * a / 6 + 20 * p - 8 * w + 1) +
      (7966187029 / 126841059) * max 0 (-95 * a / 12 - 5 * w + 1) +
      (9131417024 / 126841059) * max 0 (107 * a / 32 + 9 * w / 8 - 3 / 8) +
      (4727280529 / 42280353) * max 0 (37 * a / 12 + 3 * w - 37 / 84) +
      (4685000176 / 42280353) * max 0 (-9 * a - 3 * w + 1) +
      (18613568336 / 42280353) * max 0 (-119 * a / 32 - 3 * w / 8 + 3 / 8) +
      (18613568336 / 42280353) * max 0 (119 * a / 32 + 3 * w / 8 - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_42
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_43 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : (a + 2 * w / 3 - 19 / 150) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (4049 * a / 3282 - 225 * p / 547 - 4 * w / 547 - 109 / 15316) +
      (34 / 2735) * max 0 (-9 * a - 3 * w + 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_43
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_44 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : (a + 2 * w / 3 - 19 / 150) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (9 * a / 8 - p / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_44
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_45 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : (a + 2 * w / 3 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-903 * a / 488 - 8 * p / 5 - 511 * w / 1220 + 32449 / 102480)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_45
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_46 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : (a + 2 * w / 3 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-71690209 * a / 590564 - 897600255 * p / 1181128 + 47863765 * w / 295282 +
    724412603 / 62009220) +
      (1) * max 0 (-9 * a / 8 - 9 * w / 4 + 47 / 224) +
      (46682637 / 1181128) * max 0 (-9 * a - 3 * w + 1) +
      (46682637 / 1181128) * max 0 (19 * a / 6 + 3 * w - 37 / 84) +
      (47863765 / 1181128) * max 0 (35 * a / 6 - 47 / 84) +
      (7336699 / 295282) * max 0 (-107 * a / 12 + 20 * p - 8 * w + 1) +
      (7336699 / 295282) * max 0 (107 * a / 32 - 15 * p / 2 + 3 * w - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_46
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_47 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : (a + 2 * w / 3 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (31 * a / 4 - 85290401 * p / 114438 + 9098398 * w / 57219 - 487 / 672) +
      (4434761 / 57219) * max 0 (-27 * a / 8 - 9 * w / 8 + 3 / 8) +
      (4434761 / 114438) * max 0 (a + 20 * p - 7 * w) +
      (4434761 / 114438) * max 0 (19 * a / 6 + 3 * w - 37 / 84) +
      (4434761 / 114438) * max 0 (35 * a / 6 - 47 / 84) +
      (1000291 / 686628) * max 0 (-107 * a / 12 + 20 * p - 8 * w + 1) +
      (1000291 / 686628) * max 0 (107 * a / 32 - 15 * p / 2 + 3 * w - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_47
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_48 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : (a + 2 * w / 3 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-10053221 * a / 196104 - 6355319 * p / 8171 + 1355164 * w / 8171 + 323169 /
    65368) +
      (1) * max 0 (-3 * a - 6 * w + 47 / 84) +
      (330620 / 8171) * max 0 (19 * a / 6 + 3 * w - 37 / 84) +
      (330620 / 8171) * max 0 (35 * a / 6 - 47 / 84) +
      (2371957 / 24513) * max 0 (-107 * a / 32 + 15 * p / 2 - 3 * w + 3 / 8) +
      (2371957 / 24513) * max 0 (107 * a / 32 - 15 * p / 2 + 3 * w - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_48
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_49 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : (-41 * a / 48 - w + 47 / 336) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (564 * a / 547 - 225 * p / 547 + 186 * w / 547 - 109 / 15316)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_49
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_50 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : (-41 * a / 48 - w + 47 / 336) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (9 * a / 8 - p / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_50
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_51 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : (-41 * a / 48 - w + 47 / 336) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-473 * a / 610 - 8 * p / 5 + 221 * w / 1220 + 2701 / 14640)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_51
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_52 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : (-41 * a / 48 - w + 47 / 336) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (7 * a / 8 - 2 * p + 3 * w / 4)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_52
  exact hbound.trans_lt hcost

end O2MiddleCertificatesCell01

end Erdos361.Reciprocal
