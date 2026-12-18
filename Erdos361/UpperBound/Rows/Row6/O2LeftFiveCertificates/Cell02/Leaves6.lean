module

public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.UpperBound.Rows.Row6.O2UpperRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # O2 word certificates -/

@[expose] public section

namespace Erdos361.Row6

open Shared

variable {P : ℝ → ℝ} {a p w : ℝ}


namespace O2LeftFiveCertificatesCell02

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_54 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-1766801 * a / 4586112 - 132305 * p / 191088 - 134329 * w / 382176 + 4929325 / 28535808) +
      (132305 / 191088) * max 0 (-9 * a / 4 - 3 * w / 8 + 79 / 336) +
      (29305 / 191088) * max 0 (14 * a + 2 * w - 121 / 84) +
      (36761 / 95544) * max 0 (-17 * a / 12 + 2 * w) +
      (68609 / 191088) * max 0 (-7 * a / 8 - w / 8 + 121 / 1344)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (13 * a / 12) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (-6 * a - 5 * w + 1) (-19 * a / 4 + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-19 * a / 4 + 47 / 84) (21 * a / 4 + w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (5 / 42) (7 * a / 12 + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (7 * a / 12 + w) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (-41 * a / 12 + 37 / 84) (16 * a / 3 + w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (16 * a / 3 + w - 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (-10 * a / 3 + 37 / 84) (113 * a / 12 + 2 * w - 37 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (-103 * a / 12 - w + 1) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (17 * a / 12) (19 * a / 4 + 2 * w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (19 * a / 4 + 2 * w - 37 / 84) (3 * a / 4 + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (-25 * a / 4 + 121 / 168) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := rows.purity (11 * a / 2 + w - 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := rows.lip (5 * a - 9 / 28) (-3 * a - 2 * w + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := rows.lip (5 * a - 9 / 28) (-53 * a / 12 + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := rows.lip (-3 * a - 2 * w + 47 / 84) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 := rows.lip (-53 * a / 12 + 47 / 84) (-101 * a / 12 - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := rows.lip (-101 * a / 12 - w + 1) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 : P (-3 * a + 37 / 84) ≤ P (-17 * a / 4 + 47 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 : P (-17 * a / 4 + 47 / 84) ≤ P (-33 * a / 4 - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 : P (-33 * a / 4 - w + 1) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 : P (7 * a / 4) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r25 : P (-35 * a / 12 + 37 / 84) ≤ P (-6 * a - 4 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r26 : P (-6 * a - 4 * w + 1) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r27 : P (23 * a / 12) ≤ P (-35 * a / 4 + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r28 : P (-35 * a / 4 + 1) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r29 : P (-11 * a / 4 + 37 / 84) ≤ P (-4 * a + 47 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r30 : P (-4 * a + 47 / 84) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r31 : P (-8 * a - w + 1) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r32 := rows.lip (-91 * a / 12 - w + 1) (29 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r33 : P (-8 * a + 1) ≤ P (2 * a + w) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r34 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r35 : P (-2 * a + 37 / 84) ≤ P (-13 * a / 4 + 47 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r36 : P (-13 * a / 4 + 47 / 84) ≤ P (27 * a / 4 + w - 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r37 : P (27 * a / 4 + w - 37 / 84) ≤ P (11 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r38 := rows.lip (-79 * a / 12 - w + 1) (41 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r39 := rows.lip (-77 * a / 12 - w + 1) (43 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r40 := rows.lip (-7 * a + 1) (3 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r41 := rows.lip (-a / 12 + 37 / 84) (-4 * a / 3 + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r42 := rows.lip (-4 * a / 3 + 47 / 84) (-16 * a / 3 - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r43 := rows.lip (-16 * a / 3 - w + 1) (14 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r44 := rows.lip (14 * a / 3) (8 * a + 2 * w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r45 := rows.lip (8 * a + 2 * w - 37 / 84) (4 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r46 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r47 := clipped_slope rows.monotone rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((-11 * a / 3 + 37 / 84) - (a)) = (-7 * a / 12 + 37 / 672) by ring] at r47
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r47
  have r48 := clipped_slope rows.monotone rows.purity (21 * a / 4 + w - 37 / 84) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((5 / 42) - (21 * a / 4 + w - 37 / 84)) = (-21 * a / 32 - w / 8 + 47 / 672) by ring] at r48
  rw [max_eq_right (show 0 ≤ (-21 * a / 32 - w / 8 + 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r48
  have r49 := clipped_slope rows.monotone rows.purity (113 * a / 12 + 2 * w - 37 / 42) (-103 * a / 12 - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((-103 * a / 12 - w + 1) - (113 * a / 12 + 2 * w - 37 / 42)) = (-9 * a / 4 - 3 * w / 8 + 79 / 336) by ring] at r49
  have r50 := rows.clipped (-91 * a / 12 - w + 1) (77 * a / 12 + w - 37 / 84)
  rw [show (77 * a / 12 + w - 37 / 84) - (-91 * a / 12 - w + 1) = (14 * a + 2 * w - 121 / 84) by ring] at r50
  have r51 := rows.clipped (77 * a / 12 + w - 37 / 84) (a + 2 * w)
  rw [show (a + 2 * w) - (77 * a / 12 + w - 37 / 84) = (-65 * a / 12 + w + 37 / 84) by ring] at r51
  rw [max_eq_right (show 0 ≤ (-65 * a / 12 + w + 37 / 84) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r51
  have r52 := rows.clipped (41 * a / 12) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (41 * a / 12) = (-17 * a / 12 + 2 * w) by ring] at r52
  have r53 := rows.clipped (55 * a / 12) (-a / 12 + 37 / 84)
  rw [show (-a / 12 + 37 / 84) - (55 * a / 12) = (-14 * a / 3 + 37 / 84) by ring] at r53
  rw [max_eq_right (show 0 ≤ (-14 * a / 3 + 37 / 84) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r53
  have r54 := clipped_slope rows.monotone rows.purity (3 * a / 4 + w) (-25 * a / 4 + 121 / 168) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((-25 * a / 4 + 121 / 168) - (3 * a / 4 + w)) = (-7 * a / 8 - w / 8 + 121 / 1344) by ring] at r54
  have r55 := rows.clipped (-5 * a - 3 * w + 1) (-77 * a / 12 - w + 1)
  rw [show (-77 * a / 12 - w + 1) - (-5 * a - 3 * w + 1) = (-17 * a / 12 + 2 * w) by ring] at r55
  have r56 := clipped_slope rows.monotone rows.purity (-13 * a / 4 + 37 / 84) (11 * a / 2 + w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((11 * a / 2 + w - 37 / 84) - (-13 * a / 4 + 37 / 84)) = (35 * a / 32 + w / 8 - 37 / 336) by ring] at r56
  rw [max_eq_right (show 0 ≤ (35 * a / 32 + w / 8 - 37 / 336) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r56
  have r57 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r58 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r59 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r60 := rows.growthTwo
  have hr61D0 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-6 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr61D1 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr61D2 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr61D3 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r61 := rows.denseThree hD ![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-6 * a - 3 * w + 1) + (2 * a + w) + (2 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-6 * a - 3 * w + 1) by rfl,
        show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
        show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
        show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr61D0, hr61D1, hr61D2, hr61D3])
  rw [Fin.sum_univ_four] at r61
  simp only [windowMass,
    show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-6 * a - 3 * w + 1) by rfl,
    show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
    show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
    show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r61
  rw [show (-6 * a - 3 * w + 1) - a = (-7 * a - 3 * w + 1) by ring,
    show (2 * a + w) - a = (a + w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r61
  have hr62D0 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-5 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr62D1 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr62D2 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr62D3 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r62 := rows.denseThree hD ![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-5 * a - 3 * w + 1) + (2 * a + w) + (2 * a + w) + (2 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 3 = (2 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr62D0, hr62D1, hr62D2, hr62D3])
  rw [Fin.sum_univ_four] at r62
  simp only [windowMass,
    show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 3 = (2 * a + w) by rfl] at r62
  rw [show (-5 * a - 3 * w + 1) - a = (-6 * a - 3 * w + 1) by ring,
    show (2 * a + w) - a = (a + w) by ring] at r62
  have hr63D0 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-5 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr63D1 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr63D2 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r63 := rows.denseThree hD ![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-5 * a - 3 * w + 1) + (2 * a + 2 * w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr63D0, hr63D1, hr63D2])
  rw [Fin.sum_univ_three] at r63
  simp only [windowMass,
    show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r63
  rw [show (-5 * a - 3 * w + 1) - a = (-6 * a - 3 * w + 1) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r63
  have hr64D0 : (if (2 * a) ≤ (![(-7 * a + 1), (41 * a / 12), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr64D1 : (if (2 * a) ≤ (![(-7 * a + 1), (41 * a / 12), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (41 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr64D2 : (if (2 * a) ≤ (![(-7 * a + 1), (41 * a / 12), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r64 := rows.denseThree hD ![(-7 * a + 1), (41 * a / 12), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a + 1) + (41 * a / 12) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-7 * a + 1), (41 * a / 12), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a + 1) by rfl,
        show (![(-7 * a + 1), (41 * a / 12), (55 * a / 12)] : Fin 3 → ℝ) 1 = (41 * a / 12) by rfl,
        show (![(-7 * a + 1), (41 * a / 12), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr64D0, hr64D1, hr64D2])
  rw [Fin.sum_univ_three] at r64
  simp only [windowMass,
    show (![(-7 * a + 1), (41 * a / 12), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a + 1) by rfl,
    show (![(-7 * a + 1), (41 * a / 12), (55 * a / 12)] : Fin 3 → ℝ) 1 = (41 * a / 12) by rfl,
    show (![(-7 * a + 1), (41 * a / 12), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] at r64
  rw [show (-7 * a + 1) - a = (-8 * a + 1) by ring,
    show (41 * a / 12) - a = (29 * a / 12) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring] at r64
  have hr65D0 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr65D1 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr65D2 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr65D3 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r65 := rows.denseThree hD ![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a + 1) + (31 * a / 12) + (31 * a / 12) + (11 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 = (-7 * a + 1) by rfl,
        show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
        show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 = (31 * a / 12) by rfl,
        show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 = (11 * a / 4) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr65D0, hr65D1, hr65D2, hr65D3])
  rw [Fin.sum_univ_four] at r65
  simp only [windowMass,
    show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 = (-7 * a + 1) by rfl,
    show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
    show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 = (31 * a / 12) by rfl,
    show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 = (11 * a / 4) by rfl] at r65
  rw [show (-7 * a + 1) - a = (-8 * a + 1) by ring,
    show (31 * a / 12) - a = (19 * a / 12) by ring,
    show (11 * a / 4) - a = (7 * a / 4) by ring] at r65
  have hr66D0 : (if (2 * a) ≤ (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr66D1 : (if (2 * a) ≤ (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr66D2 : (if (2 * a) ≤ (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r66 := rows.denseThree hD ![(3 * a + w), (3 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (3 * a + w) + (3 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 0 = (3 * a + w) by rfl,
        show (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
        show (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 2 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr66D0, hr66D1, hr66D2])
  rw [Fin.sum_univ_three] at r66
  simp only [windowMass,
    show (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 0 = (3 * a + w) by rfl,
    show (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
    show (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 2 = (3 * a + w) by rfl] at r66
  rw [show (3 * a + w) - a = (2 * a + w) by ring] at r66
  have hr67D0 : (if (2 * a) ≤ (![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-79 * a / 12 - w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr67D1 : (if (2 * a) ≤ (![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr67D2 : (if (2 * a) ≤ (![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r67 := rows.denseThree hD ![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-79 * a / 12 - w + 1) + (43 * a / 12) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 0 = (-79 * a / 12 - w + 1) by rfl,
        show (![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 = (43 * a / 12) by rfl,
        show (![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr67D0, hr67D1, hr67D2])
  rw [Fin.sum_univ_three] at r67
  simp only [windowMass,
    show (![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 0 = (-79 * a / 12 - w + 1) by rfl,
    show (![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 = (43 * a / 12) by rfl,
    show (![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r67
  rw [show (-79 * a / 12 - w + 1) - a = (-91 * a / 12 - w + 1) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r67
  have hr68D0 : (if (2 * a) ≤ (![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-91 * a / 12 - w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr68D1 : (if (2 * a) ≤ (![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr68D2 : (if (2 * a) ≤ (![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r68 := rows.denseThree hD ![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-91 * a / 12 - w + 1) + (4 * a + w) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-91 * a / 12 - w + 1) by rfl,
        show (![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
        show (![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr68D0, hr68D1, hr68D2])
  rw [Fin.sum_univ_three] at r68
  simp only [windowMass,
    show (![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-91 * a / 12 - w + 1) by rfl,
    show (![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
    show (![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] at r68
  rw [show (-91 * a / 12 - w + 1) - a = (-103 * a / 12 - w + 1) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring] at r68
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (132305 / 191088 : ℝ) * r0 +
      (132305 / 191088 : ℝ) * r1 +
      (132305 / 191088 : ℝ) * r2 +
      (132305 / 191088 : ℝ) * r3 +
      (132305 / 191088 : ℝ) * r4 +
      (132305 / 191088 : ℝ) * r5 +
      (132305 / 191088 : ℝ) * r6 +
      (132305 / 191088 : ℝ) * r7 +
      (132305 / 191088 : ℝ) * r8 +
      (132305 / 191088 : ℝ) * r9 +
      (68609 / 191088 : ℝ) * r10 +
      (68609 / 191088 : ℝ) * r11 +
      (68609 / 191088 : ℝ) * r12 +
      (68609 / 191088 : ℝ) * r13 +
      (68609 / 191088 : ℝ) * r14 +
      (68609 / 191088 : ℝ) * r15 +
      (39131 / 191088 : ℝ) * r16 +
      (4913 / 31848 : ℝ) * r17 +
      (39131 / 191088 : ℝ) * r18 +
      (4913 / 31848 : ℝ) * r19 +
      (4913 / 31848 : ℝ) * r20 +
      (16319 / 63696 : ℝ) * r21 +
      (16319 / 63696 : ℝ) * r22 +
      (16319 / 63696 : ℝ) * r23 +
      (1 / 3 : ℝ) * r24 +
      (1 / 3 : ℝ) * r25 +
      (1 / 3 : ℝ) * r26 +
      (1 / 3 : ℝ) * r27 +
      (1 / 3 : ℝ) * r28 +
      (1 / 3 : ℝ) * r29 +
      (1 / 3 : ℝ) * r30 +
      (1 / 3 : ℝ) * r31 +
      (4913 / 191088 : ℝ) * r32 +
      (4913 / 47772 : ℝ) * r33 +
      (4913 / 63696 : ℝ) * r34 +
      (4913 / 63696 : ℝ) * r35 +
      (4913 / 63696 : ℝ) * r36 +
      (4913 / 63696 : ℝ) * r37 +
      (4913 / 31848 : ℝ) * r38 +
      (39131 / 191088 : ℝ) * r39 +
      (4913 / 47772 : ℝ) * r40 +
      (68609 / 191088 : ℝ) * r41 +
      (68609 / 191088 : ℝ) * r42 +
      (68609 / 191088 : ℝ) * r43 +
      (68609 / 191088 : ℝ) * r44 +
      (68609 / 191088 : ℝ) * r45 +
      (1 : ℝ) * r46 +
      (132305 / 191088 : ℝ) * r47 +
      (132305 / 191088 : ℝ) * r48 +
      (132305 / 191088 : ℝ) * r49 +
      (29305 / 191088 : ℝ) * r50 +
      (29305 / 191088 : ℝ) * r51 +
      (34391 / 191088 : ℝ) * r52 +
      (68609 / 191088 : ℝ) * r53 +
      (68609 / 191088 : ℝ) * r54 +
      (39131 / 191088 : ℝ) * r55 +
      (68609 / 191088 : ℝ) * r56 +
      (132305 / 191088 : ℝ) * r57 +
      (26935 / 47772 : ℝ) * r58 +
      (-16319 / 63696 : ℝ) * r59 +
      (1 / 3 : ℝ) * r60 +
      (39131 / 191088 : ℝ) * r61 +
      (4913 / 95544 : ℝ) * r62 +
      (29305 / 191088 : ℝ) * r63 +
      (4913 / 191088 : ℝ) * r64 +
      (4913 / 63696 : ℝ) * r65 +
      (1 / 9 : ℝ) * r66 +
      (4913 / 31848 : ℝ) * r67 +
      (1 / 3 : ℝ) * r68
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_55 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (4 * a / 3) (a + w / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (a + w / 2) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := hL (5 * a / 3) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 := hL (-9 * a + 1) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 : P (-8 * a + 1) ≤ P (2 * a + w) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 := rows.lip (-7 * a + 1) (3 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hr25D0 : (if (2 * a + w / 2) ≤ (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr25D1 : (if (2 * a + w / 2) ≤ (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr25D2 : (if (2 * a + w / 2) ≤ (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r25 := rows.denseThree hD ![(-7 * a + 1), (2 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a + 1) + (2 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-7 * a + 1) by rfl,
        show (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + w) by rfl,
        show (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr25D0, hr25D1, hr25D2])
  rw [Fin.sum_univ_three] at r25
  simp only [windowMass,
    show (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-7 * a + 1) by rfl,
    show (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + w) by rfl,
    show (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r25
  rw [show (-7 * a + 1) - a = (-8 * a + 1) by ring,
    show (2 * a + w) - a = (a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r25
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (14 / 5 : ℝ) * r0 +
      (14 / 5 : ℝ) * r1 +
      (14 / 5 : ℝ) * r2 +
      (14 / 5 : ℝ) * r3 +
      (14 / 5 : ℝ) * r4 +
      (14 / 5 : ℝ) * r5 +
      (14 / 5 : ℝ) * r6 +
      (14 / 5 : ℝ) * r7 +
      (14 / 5 : ℝ) * r8 +
      (14 / 5 : ℝ) * r9 +
      (14 / 5 : ℝ) * r10 +
      (14 / 5 : ℝ) * r11 +
      (14 / 5 : ℝ) * r12 +
      (14 / 5 : ℝ) * r13 +
      (14 / 5 : ℝ) * r14 +
      (14 / 5 : ℝ) * r15 +
      (14 / 5 : ℝ) * r16 +
      (14 / 5 : ℝ) * r17 +
      (14 / 5 : ℝ) * r18 +
      (14 / 5 : ℝ) * r19 +
      (1 : ℝ) * r20 +
      (1 : ℝ) * r21 +
      (1 : ℝ) * r22 +
      (14 / 5 : ℝ) * r23 +
      (-9 / 5 : ℝ) * r24 +
      (1 : ℝ) * r25
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_56 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (13 * a / 12) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-6 * a - 5 * w + 1) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (4 * a / 3) (a + w / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (a + w / 2) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := hL (5 * a - 9 / 28) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := hL (-a + 6 / 25) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL (5 * a / 3) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := hL (-9 * a + 1) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 : P (-8 * a + 1) ≤ P (2 * a + w) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := rows.lip (-7 * a + 1) (3 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hr24D0 : (if (6 / 25) ≤ (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr24D1 : (if (6 / 25) ≤ (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr24D2 : (if (6 / 25) ≤ (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r24 := rows.denseThree hD ![(-7 * a + 1), (2 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a + 1) + (2 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-7 * a + 1) by rfl,
        show (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + w) by rfl,
        show (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr24D0, hr24D1, hr24D2])
  rw [Fin.sum_univ_three] at r24
  simp only [windowMass,
    show (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-7 * a + 1) by rfl,
    show (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + w) by rfl,
    show (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r24
  rw [show (-7 * a + 1) - a = (-8 * a + 1) by ring,
    show (2 * a + w) - a = (a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r24
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (14 / 5 : ℝ) * r0 +
      (14 / 5 : ℝ) * r1 +
      (14 / 5 : ℝ) * r2 +
      (14 / 5 : ℝ) * r3 +
      (14 / 5 : ℝ) * r4 +
      (14 / 5 : ℝ) * r5 +
      (14 / 5 : ℝ) * r6 +
      (14 / 5 : ℝ) * r7 +
      (14 / 5 : ℝ) * r8 +
      (14 / 5 : ℝ) * r9 +
      (14 / 5 : ℝ) * r10 +
      (14 / 5 : ℝ) * r11 +
      (14 / 5 : ℝ) * r12 +
      (14 / 5 : ℝ) * r13 +
      (14 / 5 : ℝ) * r14 +
      (14 / 5 : ℝ) * r15 +
      (14 / 5 : ℝ) * r16 +
      (14 / 5 : ℝ) * r17 +
      (14 / 5 : ℝ) * r18 +
      (1 : ℝ) * r19 +
      (1 : ℝ) * r20 +
      (1 : ℝ) * r21 +
      (14 / 5 : ℝ) * r22 +
      (-9 / 5 : ℝ) * r23 +
      (1 : ℝ) * r24
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_57 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-4841 * a / 16128 - 287 * p / 288 - 2459 * w / 16128 + 75317 / 483840) +
      (1 / 8) * max 0 (-17 * a / 32 + 3 * w / 4)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (-6 * a - 5 * w + 1) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (-8 * a - 2 * w + 1) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL (5 * a - 9 / 28) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 : P (-a + 6 / 25) ≤ P (-7 * a - 3 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 := rows.lip (-a + 6 / 25) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := hL (19 * a / 12) (3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 := hL (3 / 20) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := hL (5 * a / 3) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := hL (-9 * a + 1) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r25 : P (-3 * a + 37 / 84) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r26 : P (7 * a / 4) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r27 : P (-35 * a / 12 + 37 / 84) ≤ P (11 * a / 6) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r28 : P (11 * a / 6) ≤ P (-6 * a - 4 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r29 : P (-6 * a - 4 * w + 1) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r30 : P (-17 * a / 6 + 37 / 84) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r31 : P (23 * a / 12) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r32 : P (-11 * a / 4 + 37 / 84) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r33 : P (-8 * a - w + 1) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r34 := hL (-13 * a / 6 + 37 / 84) (-3 * a + 13 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r35 := hL (-3 * a + 13 / 25) (6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r36 : P (-8 * a + 1) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r37 := rows.lip (-7 * a + 1) (-a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r38 : P (-a + 37 / 84) ≤ P (15 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r39 := rows.lip (-a + 13 / 25) (2 * a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r40 := rows.lip (2 * a + 6 / 25) (-4 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r41 := rows.lip (-4 * a - 3 * w + 1) (55 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r42 := rows.lip (55 * a / 12) (3 * a + 3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r43 := rows.lip (3 * a + 3 / 20) (-a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r44 := rows.lip (-a / 12 + 37 / 84) (14 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r45 := rows.lip (14 * a / 3) (-6 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r46 := rows.lip (-6 * a + 1) (4 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r47 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r48 := clipped_slope rows.monotone hL (29 * a / 12) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((a + 2 * w) - (29 * a / 12)) = (-17 * a / 32 + 3 * w / 4) by ring] at r48
  have r49 := clipped_slope rows.monotone hL (-a + 6 / 25) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((19 * a / 12) - (-a + 6 / 25)) = (31 * a / 32 - 9 / 100) by ring] at r49
  rw [max_eq_right (show 0 ≤ (31 * a / 32 - 9 / 100) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r49
  have r50 := rows.zero (3 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r51 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r52 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r53 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r54 := rows.repeated 1 (7 * a / 4) (37 / 84) (3 * a / 4) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by norm_num) (by rw [show (7 * a / 4) - a = (3 * a / 4) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (7 * a / 4) (37 / 84) (3 * a / 4) = (5 * a / 8 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r54
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r54
  rw [show (7 * a / 4) - a = (3 * a / 4) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (5 * a / 8 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])),
    zero_div,
    add_zero] at r54
  have r55 := rows.growthTwo
  have hr56D0 : (if (3 * a) ≤ (![(-7 * a + 1), (2 * a + 6 / 25), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr56D1 : (if (3 * a) ≤ (![(-7 * a + 1), (2 * a + 6 / 25), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (2 * a + 6 / 25) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr56D2 : (if (3 * a) ≤ (![(-7 * a + 1), (2 * a + 6 / 25), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r56 := rows.denseThree hD ![(-7 * a + 1), (2 * a + 6 / 25), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a + 1) + (2 * a + 6 / 25) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-7 * a + 1), (2 * a + 6 / 25), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-7 * a + 1) by rfl,
        show (![(-7 * a + 1), (2 * a + 6 / 25), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (2 * a + 6 / 25) by rfl,
        show (![(-7 * a + 1), (2 * a + 6 / 25), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr56D0, hr56D1, hr56D2])
  rw [Fin.sum_univ_three] at r56
  simp only [windowMass,
    show (![(-7 * a + 1), (2 * a + 6 / 25), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-7 * a + 1) by rfl,
    show (![(-7 * a + 1), (2 * a + 6 / 25), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (2 * a + 6 / 25) by rfl,
    show (![(-7 * a + 1), (2 * a + 6 / 25), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r56
  rw [show (-7 * a + 1) - a = (-8 * a + 1) by ring,
    show (2 * a + 6 / 25) - a = (a + 6 / 25) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r56
  have hr57D0 : (if (3 * a) ≤ (![(15 * a / 4), (15 * a / 4), (15 * a / 4)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (15 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr57D1 : (if (3 * a) ≤ (![(15 * a / 4), (15 * a / 4), (15 * a / 4)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (15 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr57D2 : (if (3 * a) ≤ (![(15 * a / 4), (15 * a / 4), (15 * a / 4)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (15 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r57 := rows.denseThree hD ![(15 * a / 4), (15 * a / 4), (15 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (15 * a / 4) + (15 * a / 4) + (15 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(15 * a / 4), (15 * a / 4), (15 * a / 4)] : Fin 3 → ℝ) 0 = (15 * a / 4) by rfl,
        show (![(15 * a / 4), (15 * a / 4), (15 * a / 4)] : Fin 3 → ℝ) 1 = (15 * a / 4) by rfl,
        show (![(15 * a / 4), (15 * a / 4), (15 * a / 4)] : Fin 3 → ℝ) 2 = (15 * a / 4) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr57D0, hr57D1, hr57D2])
  rw [Fin.sum_univ_three] at r57
  simp only [windowMass,
    show (![(15 * a / 4), (15 * a / 4), (15 * a / 4)] : Fin 3 → ℝ) 0 = (15 * a / 4) by rfl,
    show (![(15 * a / 4), (15 * a / 4), (15 * a / 4)] : Fin 3 → ℝ) 1 = (15 * a / 4) by rfl,
    show (![(15 * a / 4), (15 * a / 4), (15 * a / 4)] : Fin 3 → ℝ) 2 = (15 * a / 4) by rfl] at r57
  rw [show (15 * a / 4) - a = (11 * a / 4) by ring] at r57
  have hr58D0 : (if (3 / 20) ≤ (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-13 * a / 6 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr58D1 : (if (3 / 20) ≤ (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr58D2 : (if (3 / 20) ≤ (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr58D3 : (if (3 / 20) ≤ (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r58 := rows.denseFour hD4 ![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-13 * a / 6 + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-13 * a / 6 + 37 / 84) by rfl,
        show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr58D0, hr58D1, hr58D2, hr58D3])
  rw [Fin.sum_univ_four] at r58
  simp only [windowMass,
    show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-13 * a / 6 + 37 / 84) by rfl,
    show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r58
  rw [show (-13 * a / 6 + 37 / 84) - a = (-19 * a / 6 + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r58
  have hr59D0 : (if (3 / 20) ≤ (![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr59D1 : (if (3 / 20) ≤ (![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (29 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr59D2 : (if (3 / 20) ≤ (![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr59D3 : (if (3 / 20) ≤ (![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r59 := rows.denseFour hD4 ![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-a + 37 / 84) + (29 * a / 12) + (11 * a / 4) + (11 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)] : Fin 4 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)] : Fin 4 → ℝ) 1 = (29 * a / 12) by rfl,
        show (![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)] : Fin 4 → ℝ) 2 = (11 * a / 4) by rfl,
        show (![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)] : Fin 4 → ℝ) 3 = (11 * a / 4) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr59D0, hr59D1, hr59D2, hr59D3])
  rw [Fin.sum_univ_four] at r59
  simp only [windowMass,
    show (![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)] : Fin 4 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)] : Fin 4 → ℝ) 1 = (29 * a / 12) by rfl,
    show (![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)] : Fin 4 → ℝ) 2 = (11 * a / 4) by rfl,
    show (![(-a + 37 / 84), (29 * a / 12), (11 * a / 4), (11 * a / 4)] : Fin 4 → ℝ) 3 = (11 * a / 4) by rfl] at r59
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (29 * a / 12) - a = (17 * a / 12) by ring,
    show (11 * a / 4) - a = (7 * a / 4) by ring] at r59
  have hr60D0 : (if (3 * a) ≤ (![(-2 * a + 13 / 25), (a + 6 / 25), (2 * a + 6 / 25)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-2 * a + 13 / 25) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr60D1 : (if (3 * a) ≤ (![(-2 * a + 13 / 25), (a + 6 / 25), (2 * a + 6 / 25)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (a + 6 / 25) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr60D2 : (if (3 * a) ≤ (![(-2 * a + 13 / 25), (a + 6 / 25), (2 * a + 6 / 25)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (2 * a + 6 / 25) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r60 := rows.denseThree hD ![(-2 * a + 13 / 25), (a + 6 / 25), (2 * a + 6 / 25)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 13 / 25) + (a + 6 / 25) + (2 * a + 6 / 25) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 13 / 25), (a + 6 / 25), (2 * a + 6 / 25)] : Fin 3 → ℝ) 0 = (-2 * a + 13 / 25) by rfl,
        show (![(-2 * a + 13 / 25), (a + 6 / 25), (2 * a + 6 / 25)] : Fin 3 → ℝ) 1 = (a + 6 / 25) by rfl,
        show (![(-2 * a + 13 / 25), (a + 6 / 25), (2 * a + 6 / 25)] : Fin 3 → ℝ) 2 = (2 * a + 6 / 25) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr60D0, hr60D1, hr60D2])
  rw [Fin.sum_univ_three] at r60
  simp only [windowMass,
    show (![(-2 * a + 13 / 25), (a + 6 / 25), (2 * a + 6 / 25)] : Fin 3 → ℝ) 0 = (-2 * a + 13 / 25) by rfl,
    show (![(-2 * a + 13 / 25), (a + 6 / 25), (2 * a + 6 / 25)] : Fin 3 → ℝ) 1 = (a + 6 / 25) by rfl,
    show (![(-2 * a + 13 / 25), (a + 6 / 25), (2 * a + 6 / 25)] : Fin 3 → ℝ) 2 = (2 * a + 6 / 25) by rfl] at r60
  rw [show (-2 * a + 13 / 25) - a = (-3 * a + 13 / 25) by ring,
    show (a + 6 / 25) - a = (6 / 25) by ring,
    show (2 * a + 6 / 25) - a = (a + 6 / 25) by ring] at r60
  have hr61D0 : (if (3 * a) ≤ (![(-a + 13 / 25), (a + 6 / 25), (a + 6 / 25)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 13 / 25) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr61D1 : (if (3 * a) ≤ (![(-a + 13 / 25), (a + 6 / 25), (a + 6 / 25)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (a + 6 / 25) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr61D2 : (if (3 * a) ≤ (![(-a + 13 / 25), (a + 6 / 25), (a + 6 / 25)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (a + 6 / 25) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r61 := rows.denseThree hD ![(-a + 13 / 25), (a + 6 / 25), (a + 6 / 25)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-a + 13 / 25) + (a + 6 / 25) + (a + 6 / 25) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 13 / 25), (a + 6 / 25), (a + 6 / 25)] : Fin 3 → ℝ) 0 = (-a + 13 / 25) by rfl,
        show (![(-a + 13 / 25), (a + 6 / 25), (a + 6 / 25)] : Fin 3 → ℝ) 1 = (a + 6 / 25) by rfl,
        show (![(-a + 13 / 25), (a + 6 / 25), (a + 6 / 25)] : Fin 3 → ℝ) 2 = (a + 6 / 25) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr61D0, hr61D1, hr61D2])
  rw [Fin.sum_univ_three] at r61
  simp only [windowMass,
    show (![(-a + 13 / 25), (a + 6 / 25), (a + 6 / 25)] : Fin 3 → ℝ) 0 = (-a + 13 / 25) by rfl,
    show (![(-a + 13 / 25), (a + 6 / 25), (a + 6 / 25)] : Fin 3 → ℝ) 1 = (a + 6 / 25) by rfl,
    show (![(-a + 13 / 25), (a + 6 / 25), (a + 6 / 25)] : Fin 3 → ℝ) 2 = (a + 6 / 25) by rfl] at r61
  rw [show (-a + 13 / 25) - a = (-2 * a + 13 / 25) by ring,
    show (a + 6 / 25) - a = (6 / 25) by ring] at r61
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (359 / 288 : ℝ) * r0 +
      (359 / 288 : ℝ) * r1 +
      (359 / 288 : ℝ) * r2 +
      (359 / 288 : ℝ) * r3 +
      (359 / 288 : ℝ) * r4 +
      (359 / 288 : ℝ) * r5 +
      (359 / 288 : ℝ) * r6 +
      (359 / 288 : ℝ) * r7 +
      (359 / 288 : ℝ) * r8 +
      (359 / 288 : ℝ) * r9 +
      (359 / 288 : ℝ) * r10 +
      (359 / 288 : ℝ) * r11 +
      (359 / 288 : ℝ) * r12 +
      (323 / 288 : ℝ) * r13 +
      (323 / 288 : ℝ) * r14 +
      (323 / 288 : ℝ) * r15 +
      (251 / 288 : ℝ) * r16 +
      (251 / 288 : ℝ) * r17 +
      (3865 / 24192 : ℝ) * r18 +
      (3865 / 24192 : ℝ) * r19 +
      (251 / 288 : ℝ) * r20 +
      (251 / 288 : ℝ) * r21 +
      (251 / 288 : ℝ) * r22 +
      (251 / 288 : ℝ) * r23 +
      (251 / 288 : ℝ) * r24 +
      (1 / 4 : ℝ) * r25 +
      (1 / 8 : ℝ) * r26 +
      (1 / 8 : ℝ) * r27 +
      (1 / 8 : ℝ) * r28 +
      (1 / 8 : ℝ) * r29 +
      (1 / 8 : ℝ) * r30 +
      (1 / 8 : ℝ) * r31 +
      (1 / 8 : ℝ) * r32 +
      (1 / 8 : ℝ) * r33 +
      (1 / 4 : ℝ) * r34 +
      (3 / 16 : ℝ) * r35 +
      (1 / 8 : ℝ) * r36 +
      (1 / 8 : ℝ) * r37 +
      (1 / 4 : ℝ) * r38 +
      (1 / 16 : ℝ) * r39 +
      (1 / 4 : ℝ) * r40 +
      (1 / 4 : ℝ) * r41 +
      (1 / 4 : ℝ) * r42 +
      (1 / 4 : ℝ) * r43 +
      (1 / 4 : ℝ) * r44 +
      (1 / 4 : ℝ) * r45 +
      (1 / 4 : ℝ) * r46 +
      (1 / 4 : ℝ) * r47 +
      (1 / 8 : ℝ) * r48 +
      (251 / 288 : ℝ) * r49 +
      (3 / 8 : ℝ) * r50 +
      (359 / 288 : ℝ) * r51 +
      (-251 / 288 : ℝ) * r52 +
      (1 / 4 : ℝ) * r53 +
      (3 / 8 : ℝ) * r54 +
      (1 / 8 : ℝ) * r55 +
      (1 / 8 : ℝ) * r56 +
      (1 / 12 : ℝ) * r57 +
      (1 / 4 : ℝ) * r58 +
      (1 / 8 : ℝ) * r59 +
      (1 / 16 : ℝ) * r60 +
      (1 / 16 : ℝ) * r61
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_58 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-331739 * a / 122 - 151139 * p / 61 + 100861 * w / 488 + 3672357 / 13664)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (-6 * a - 5 * w + 1) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (-8 * a - 2 * w + 1) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL4 (5 * a - 9 / 28) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := hL (-a + 6 / 25) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 := hL4 (-7 * a - 3 * w + 1) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := hL4 (19 * a / 12) (3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 := hL (3 / 20) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := hL (5 * a / 3) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := hL (-9 * a + 1) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r25 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r26 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r27 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r28 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r28
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (151200 / 61 : ℝ) * r0 +
      (151200 / 61 : ℝ) * r1 +
      (151200 / 61 : ℝ) * r2 +
      (151200 / 61 : ℝ) * r3 +
      (151200 / 61 : ℝ) * r4 +
      (151200 / 61 : ℝ) * r5 +
      (151200 / 61 : ℝ) * r6 +
      (151200 / 61 : ℝ) * r7 +
      (151200 / 61 : ℝ) * r8 +
      (151200 / 61 : ℝ) * r9 +
      (151200 / 61 : ℝ) * r10 +
      (151200 / 61 : ℝ) * r11 +
      (151200 / 61 : ℝ) * r12 +
      (151200 / 61 : ℝ) * r13 +
      (151200 / 61 : ℝ) * r14 +
      (151200 / 61 : ℝ) * r15 +
      (151200 / 61 : ℝ) * r16 +
      (151200 / 61 : ℝ) * r17 +
      (151200 / 61 : ℝ) * r18 +
      (151200 / 61 : ℝ) * r19 +
      (151200 / 61 : ℝ) * r20 +
      (151200 / 61 : ℝ) * r21 +
      (151200 / 61 : ℝ) * r22 +
      (151200 / 61 : ℝ) * r23 +
      (151200 / 61 : ℝ) * r24 +
      (151200 / 61 : ℝ) * r25 +
      (-151200 / 61 : ℝ) * r26 +
      (1 : ℝ) * r27 +
      (1 : ℝ) * r28
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_59 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (1027 * a / 2832 - 13 * p / 36 - 689 * w / 5664 + 113 / 1344) +
      (182 / 177) * max 0 (-17 * a / 96 + w / 4)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (-6 * a - 5 * w + 1) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (-8 * a - 2 * w + 1) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (-10 * a / 3 + 37 / 84) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := rows.purity (2 * w) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 := hL (-7 * a - 3 * w + 1) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := hL (5 * a / 3) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := hL (-9 * a + 1) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := hL (-13 * a / 6 + 37 / 84) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r25 := hL (-6 * a - 3 * w + 1) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r26 := hL (31 * a / 12) (-25 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r27 := hL (-25 * a / 12 + 37 / 84) (8 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r28 := hL (8 * a / 3) (-8 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r29 := hL (-8 * a + 1) (2 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r30 := hL (2 * a + w) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r31 := clipped_slope rows.monotone rows.purity (17 * a / 12) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((2 * w) - (17 * a / 12)) = (-17 * a / 96 + w / 4) by ring] at r31
  have r32 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r33 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r34 := rows.pure (-13 * a / 6 + 37 / 84) (-a + 37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r34
  rw [show (-13 * a / 6 + 37 / 84) - a = (-19 * a / 6 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r34
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (49 / 36 : ℝ) * r0 +
      (49 / 36 : ℝ) * r1 +
      (49 / 36 : ℝ) * r2 +
      (49 / 36 : ℝ) * r3 +
      (49 / 36 : ℝ) * r4 +
      (49 / 36 : ℝ) * r5 +
      (49 / 36 : ℝ) * r6 +
      (49 / 36 : ℝ) * r7 +
      (49 / 36 : ℝ) * r8 +
      (49 / 36 : ℝ) * r9 +
      (49 / 36 : ℝ) * r10 +
      (49 / 36 : ℝ) * r11 +
      (182 / 177 : ℝ) * r12 +
      (707 / 2124 : ℝ) * r13 +
      (49 / 36 : ℝ) * r14 +
      (49 / 36 : ℝ) * r15 +
      (49 / 36 : ℝ) * r16 +
      (13 / 36 : ℝ) * r17 +
      (13 / 36 : ℝ) * r18 +
      (13 / 36 : ℝ) * r19 +
      (13 / 36 : ℝ) * r20 +
      (13 / 36 : ℝ) * r21 +
      (13 / 36 : ℝ) * r22 +
      (13 / 36 : ℝ) * r23 +
      (1 : ℝ) * r24 +
      (1 : ℝ) * r25 +
      (1 : ℝ) * r26 +
      (1 : ℝ) * r27 +
      (1 : ℝ) * r28 +
      (1 : ℝ) * r29 +
      (1 : ℝ) * r30 +
      (182 / 177 : ℝ) * r31 +
      (49 / 36 : ℝ) * r32 +
      (-13 / 36 : ℝ) * r33 +
      (1 : ℝ) * r34
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_60 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (13 * a / 72 - 13 * p / 36 + 13 * w / 96 + 113 / 1344)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (-8 * a - 2 * w + 1) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (-10 * a / 3 + 37 / 84) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (2 * w) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := hL (-7 * a - 3 * w + 1) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 := hL (5 * a / 3) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := hL (-9 * a + 1) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 := hL (-13 * a / 6 + 37 / 84) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := hL (-6 * a - 3 * w + 1) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := hL (31 * a / 12) (-25 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := hL (-25 * a / 12 + 37 / 84) (8 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r25 := hL (8 * a / 3) (-8 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r26 := hL (-8 * a + 1) (2 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r27 := hL (2 * a + w) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r28 := clipped_slope rows.monotone rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((7 * a / 6) - (-43 * a / 12 + 37 / 84)) = (19 * a / 32 - 37 / 672) by ring] at r28
  rw [max_eq_right (show 0 ≤ (19 * a / 32 - 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r28
  have r29 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r30 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r31 := rows.pure (-13 * a / 6 + 37 / 84) (-a + 37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r31
  rw [show (-13 * a / 6 + 37 / 84) - a = (-19 * a / 6 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r31
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (49 / 36 : ℝ) * r0 +
      (49 / 36 : ℝ) * r1 +
      (49 / 36 : ℝ) * r2 +
      (49 / 36 : ℝ) * r3 +
      (49 / 36 : ℝ) * r4 +
      (49 / 36 : ℝ) * r5 +
      (49 / 36 : ℝ) * r6 +
      (49 / 36 : ℝ) * r7 +
      (49 / 36 : ℝ) * r8 +
      (49 / 36 : ℝ) * r9 +
      (49 / 36 : ℝ) * r10 +
      (49 / 36 : ℝ) * r11 +
      (49 / 36 : ℝ) * r12 +
      (49 / 36 : ℝ) * r13 +
      (13 / 36 : ℝ) * r14 +
      (13 / 36 : ℝ) * r15 +
      (13 / 36 : ℝ) * r16 +
      (13 / 36 : ℝ) * r17 +
      (13 / 36 : ℝ) * r18 +
      (13 / 36 : ℝ) * r19 +
      (13 / 36 : ℝ) * r20 +
      (1 : ℝ) * r21 +
      (1 : ℝ) * r22 +
      (1 : ℝ) * r23 +
      (1 : ℝ) * r24 +
      (1 : ℝ) * r25 +
      (1 : ℝ) * r26 +
      (1 : ℝ) * r27 +
      (49 / 36 : ℝ) * r28 +
      (49 / 36 : ℝ) * r29 +
      (-13 / 36 : ℝ) * r30 +
      (1 : ℝ) * r31
  exact hbound.trans hcost

end O2LeftFiveCertificatesCell02

end Erdos361.Row6
