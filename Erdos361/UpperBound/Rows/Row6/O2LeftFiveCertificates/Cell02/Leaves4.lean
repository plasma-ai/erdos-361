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
theorem left_five_leaf_40 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-474061 * a / 509568 - 132305 * p / 191088 + 17751 * w / 42464 + 4929325 / 28535808) +
      (132305 / 191088) * max 0 (-9 * a / 4 - 3 * w / 8 + 79 / 336) +
      (29305 / 191088) * max 0 (14 * a + 2 * w - 121 / 84) +
      (68609 / 191088) * max 0 (-7 * a / 8 - w / 8 + 121 / 1344)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (13 * a / 12) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (-6 * a - 5 * w + 1) (-19 * a / 4 + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-19 * a / 4 + 47 / 84) (21 * a / 4 + w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (5 / 42) (7 * a / 12 + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (7 * a / 12 + w) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (-41 * a / 12 + 37 / 84) (16 * a / 3 + w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (16 * a / 3 + w - 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (-10 * a / 3 + 37 / 84) (113 * a / 12 + 2 * w - 37 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (-103 * a / 12 - w + 1) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (17 * a / 12) (19 * a / 4 + 2 * w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (19 * a / 4 + 2 * w - 37 / 84) (3 * a / 4 + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (-25 * a / 4 + 121 / 168) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := rows.purity (11 * a / 2 + w - 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := rows.lip (5 * a - 9 / 28) (-3 * a - 2 * w + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := rows.lip (5 * a - 9 / 28) (-53 * a / 12 + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := rows.lip (-3 * a - 2 * w + 47 / 84) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := rows.lip (-53 * a / 12 + 47 / 84) (-101 * a / 12 - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 := rows.lip (-101 * a / 12 - w + 1) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 : P (-3 * a + 37 / 84) ≤ P (-17 * a / 4 + 47 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r22 : P (-17 * a / 4 + 47 / 84) ≤ P (-33 * a / 4 - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r23 : P (-33 * a / 4 - w + 1) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r24 : P (7 * a / 4) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 : P (-35 * a / 12 + 37 / 84) ≤ P (-6 * a - 4 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 : P (-6 * a - 4 * w + 1) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r27 : P (23 * a / 12) ≤ P (-35 * a / 4 + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r28 : P (-35 * a / 4 + 1) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r29 : P (-11 * a / 4 + 37 / 84) ≤ P (-4 * a + 47 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r30 : P (-4 * a + 47 / 84) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r31 : P (-8 * a - w + 1) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r32 := rows.lip (-91 * a / 12 - w + 1) (29 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r33 : P (-8 * a + 1) ≤ P (2 * a + w) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r34 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r35 : P (-2 * a + 37 / 84) ≤ P (-13 * a / 4 + 47 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r36 : P (-13 * a / 4 + 47 / 84) ≤ P (27 * a / 4 + w - 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r37 : P (27 * a / 4 + w - 37 / 84) ≤ P (11 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r38 := rows.lip (-79 * a / 12 - w + 1) (41 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r39 := rows.lip (-77 * a / 12 - w + 1) (43 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r40 := rows.lip (-7 * a + 1) (3 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r41 := rows.lip (-a / 12 + 37 / 84) (-4 * a / 3 + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r42 := rows.lip (-4 * a / 3 + 47 / 84) (-16 * a / 3 - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r43 := rows.lip (-16 * a / 3 - w + 1) (14 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r44 := rows.lip (14 * a / 3) (8 * a + 2 * w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r45 := rows.lip (8 * a + 2 * w - 37 / 84) (4 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r46 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r47 := clipped_slope rows.monotone rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((-11 * a / 3 + 37 / 84) - (a)) = (-7 * a / 12 + 37 / 672) by ring] at r47
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r47
  have r48 := clipped_slope rows.monotone rows.purity (21 * a / 4 + w - 37 / 84) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((5 / 42) - (21 * a / 4 + w - 37 / 84)) = (-21 * a / 32 - w / 8 + 47 / 672) by ring] at r48
  rw [max_eq_right (show 0 ≤ (-21 * a / 32 - w / 8 + 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r48
  have r49 := clipped_slope rows.monotone rows.purity (113 * a / 12 + 2 * w - 37 / 42) (-103 * a / 12 - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((-103 * a / 12 - w + 1) - (113 * a / 12 + 2 * w - 37 / 42)) = (-9 * a / 4 - 3 * w / 8 + 79 / 336) by ring] at r49
  have r50 := rows.clipped (-91 * a / 12 - w + 1) (77 * a / 12 + w - 37 / 84)
  rw [show (77 * a / 12 + w - 37 / 84) - (-91 * a / 12 - w + 1) = (14 * a + 2 * w - 121 / 84) by ring] at r50
  have r51 := rows.clipped (77 * a / 12 + w - 37 / 84) (a + 2 * w)
  rw [show (a + 2 * w) - (77 * a / 12 + w - 37 / 84) = (-65 * a / 12 + w + 37 / 84) by ring] at r51
  rw [max_eq_right (show 0 ≤ (-65 * a / 12 + w + 37 / 84) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r51
  have r52 := rows.clipped (41 * a / 12) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (41 * a / 12) = (-17 * a / 12 + 2 * w) by ring] at r52
  rw [max_eq_right (show 0 ≤ (-17 * a / 12 + 2 * w) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r52
  have r53 := rows.clipped (55 * a / 12) (-a / 12 + 37 / 84)
  rw [show (-a / 12 + 37 / 84) - (55 * a / 12) = (-14 * a / 3 + 37 / 84) by ring] at r53
  rw [max_eq_right (show 0 ≤ (-14 * a / 3 + 37 / 84) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r53
  have r54 := clipped_slope rows.monotone rows.purity (3 * a / 4 + w) (-25 * a / 4 + 121 / 168) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((-25 * a / 4 + 121 / 168) - (3 * a / 4 + w)) = (-7 * a / 8 - w / 8 + 121 / 1344) by ring] at r54
  have r55 := rows.clipped (-5 * a - 3 * w + 1) (-77 * a / 12 - w + 1)
  rw [show (-77 * a / 12 - w + 1) - (-5 * a - 3 * w + 1) = (-17 * a / 12 + 2 * w) by ring] at r55
  rw [max_eq_right (show 0 ≤ (-17 * a / 12 + 2 * w) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r55
  have r56 := clipped_slope rows.monotone rows.purity (-13 * a / 4 + 37 / 84) (11 * a / 2 + w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((11 * a / 2 + w - 37 / 84) - (-13 * a / 4 + 37 / 84)) = (35 * a / 32 + w / 8 - 37 / 336) by ring] at r56
  rw [max_eq_right (show 0 ≤ (35 * a / 32 + w / 8 - 37 / 336) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r56
  have r57 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r58 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r59 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r60 := rows.growthTwo
  have hr61D0 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-6 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr61D1 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr61D2 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr61D3 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r61 := rows.denseThree hD ![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-6 * a - 3 * w + 1) + (2 * a + w) + (2 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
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
    have h : ((2 * a) : ℝ) ≤ (-5 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr62D1 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr62D2 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr62D3 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r62 := rows.denseThree hD ![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-5 * a - 3 * w + 1) + (2 * a + w) + (2 * a + w) + (2 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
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
    have h : ((2 * a) : ℝ) ≤ (-5 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr63D1 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr63D2 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r63 := rows.denseThree hD ![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-5 * a - 3 * w + 1) + (2 * a + 2 * w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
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
    have h : ((2 * a) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr64D1 : (if (2 * a) ≤ (![(-7 * a + 1), (41 * a / 12), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (41 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr64D2 : (if (2 * a) ≤ (![(-7 * a + 1), (41 * a / 12), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r64 := rows.denseThree hD ![(-7 * a + 1), (41 * a / 12), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-7 * a + 1) + (41 * a / 12) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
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
    have h : ((2 * a) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr65D1 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr65D2 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr65D3 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r65 := rows.denseThree hD ![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-7 * a + 1) + (31 * a / 12) + (31 * a / 12) + (11 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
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
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr66D1 : (if (2 * a) ≤ (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr66D2 : (if (2 * a) ≤ (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r66 := rows.denseThree hD ![(3 * a + w), (3 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (3 * a + w) + (3 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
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
    have h : ((2 * a) : ℝ) ≤ (-79 * a / 12 - w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr67D1 : (if (2 * a) ≤ (![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr67D2 : (if (2 * a) ≤ (![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r67 := rows.denseThree hD ![(-79 * a / 12 - w + 1), (43 * a / 12), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-79 * a / 12 - w + 1) + (43 * a / 12) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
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
    have h : ((2 * a) : ℝ) ≤ (-91 * a / 12 - w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr68D1 : (if (2 * a) ≤ (![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr68D2 : (if (2 * a) ≤ (![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r68 := rows.denseThree hD ![(-91 * a / 12 - w + 1), (4 * a + w), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-91 * a / 12 - w + 1) + (4 * a + w) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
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
theorem left_five_leaf_41 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (4 * a / 3) (a + w / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (a + w / 2) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL (5 * a / 3) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := hL (-9 * a + 1) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 : P (-8 * a + 1) ≤ P (2 * a + w) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 := rows.lip (-7 * a + 1) (3 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r22 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r23 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r24 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hr25D0 : (if (2 * a + w / 2) ≤ (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr25D1 : (if (2 * a + w / 2) ≤ (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr25D2 : (if (2 * a + w / 2) ≤ (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r25 := rows.denseThree hD ![(-7 * a + 1), (2 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-7 * a + 1) + (2 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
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
theorem left_five_leaf_42 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-6 * a - 5 * w + 1) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (4 * a / 3) (a + w / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (a + w / 2) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := hL (5 * a - 9 / 28) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := hL (-a + 6 / 25) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := hL (5 * a / 3) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL (-9 * a + 1) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 : P (-8 * a + 1) ≤ P (2 * a + w) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 := rows.lip (-7 * a + 1) (3 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r22 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r23 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hr24D0 : (if (6 / 25) ≤ (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr24D1 : (if (6 / 25) ≤ (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr24D2 : (if (6 / 25) ≤ (![(-7 * a + 1), (2 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r24 := rows.denseThree hD ![(-7 * a + 1), (2 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-7 * a + 1) + (2 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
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
theorem left_five_leaf_43 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-1811377202050689 * a / 7927253564533936 - 6885149917770033 * p / 87199789209873296 + 3610964866032699 * w / 15854507129067872 + 6605334087032060489 / 58598258349034854912)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (-6 * a - 5 * w + 1) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (-8 * a - 2 * w + 1) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := hL (5 * a - 9 / 28) (a - w + 5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL (-a + 6 / 25) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := hL (19 * a / 12) (3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 := hL (3 / 20) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r22 := hL (5 * a / 3) (9 * a + 3 * w - 37 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r23 := hL (9 * a + 3 * w - 37 / 42) (5 * a + 2 * w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r24 := hL (5 * a + 2 * w - 37 / 84) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 : P (-3 * a + 37 / 84) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 := hL (-13 * a / 6 + 37 / 84) (2 * a - w + 5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r27 := hL (2 * a - w + 5 / 42) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r28 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r29 := rows.lip (-5 * a - 3 * w + 1) (a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r30 := rows.lip (a + 6 / 25) (43 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r31 := rows.lip (-a / 6 + 37 / 84) (8 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r32 := rows.lip (-4 * a - 3 * w + 1) (2 * a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r33 := rows.lip (2 * a + 6 / 25) (55 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r34 := rows.lip (55 * a / 12) (3 * a + 3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r35 := rows.lip (3 * a + 3 / 20) (-a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r36 := rows.lip (-a / 12 + 37 / 84) (14 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r37 := rows.lip (14 * a / 3) (-6 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r38 := rows.lip (-6 * a + 1) (4 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r39 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r40 := rows.clipped (8 * a - 9 / 28) (2 * a + 6 / 25)
  rw [show (2 * a + 6 / 25) - (8 * a - 9 / 28) = (-6 * a + 393 / 700) by ring] at r40
  rw [max_eq_right (show 0 ≤ (-6 * a + 393 / 700) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r40
  have r41 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (3 / 8) * ((-a + 6 / 25) - (5 * a - 9 / 28)) = (-9 * a / 4 + 1179 / 5600) by ring] at r41
  rw [max_eq_right (show 0 ≤ (-9 * a / 4 + 1179 / 5600) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r41
  have r42 := rows.zero (8 * a + 3 * w - 37 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r43 := rows.zero (3 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r44 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r45 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r46 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r47 := rows.repeated 1 (7 * a / 4) (37 / 84) (3 * a / 4) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num) (by rw [show (7 * a / 4) - a = (3 * a / 4) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (7 * a / 4) (37 / 84) (3 * a / 4) = (5 * a / 8 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r47
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r47
  rw [show (7 * a / 4) - a = (3 * a / 4) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (5 * a / 8 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])),
    zero_div,
    add_zero] at r47
  have hr48D0 : (if (3 * a) ≤ (![(-5 * a - 3 * w + 1), (-5 * a - 3 * w + 1), (-a / 6 + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-5 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr48D1 : (if (3 * a) ≤ (![(-5 * a - 3 * w + 1), (-5 * a - 3 * w + 1), (-a / 6 + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-5 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr48D2 : (if (3 * a) ≤ (![(-5 * a - 3 * w + 1), (-5 * a - 3 * w + 1), (-a / 6 + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a / 6 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r48 := rows.denseThree hD ![(-5 * a - 3 * w + 1), (-5 * a - 3 * w + 1), (-a / 6 + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-5 * a - 3 * w + 1) + (-5 * a - 3 * w + 1) + (-a / 6 + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_three,
        show (![(-5 * a - 3 * w + 1), (-5 * a - 3 * w + 1), (-a / 6 + 37 / 84)] : Fin 3 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
        show (![(-5 * a - 3 * w + 1), (-5 * a - 3 * w + 1), (-a / 6 + 37 / 84)] : Fin 3 → ℝ) 1 = (-5 * a - 3 * w + 1) by rfl,
        show (![(-5 * a - 3 * w + 1), (-5 * a - 3 * w + 1), (-a / 6 + 37 / 84)] : Fin 3 → ℝ) 2 = (-a / 6 + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr48D0, hr48D1, hr48D2])
  rw [Fin.sum_univ_three] at r48
  simp only [windowMass,
    show (![(-5 * a - 3 * w + 1), (-5 * a - 3 * w + 1), (-a / 6 + 37 / 84)] : Fin 3 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
    show (![(-5 * a - 3 * w + 1), (-5 * a - 3 * w + 1), (-a / 6 + 37 / 84)] : Fin 3 → ℝ) 1 = (-5 * a - 3 * w + 1) by rfl,
    show (![(-5 * a - 3 * w + 1), (-5 * a - 3 * w + 1), (-a / 6 + 37 / 84)] : Fin 3 → ℝ) 2 = (-a / 6 + 37 / 84) by rfl] at r48
  rw [show (-5 * a - 3 * w + 1) - a = (-6 * a - 3 * w + 1) by ring,
    show (-a / 6 + 37 / 84) - a = (-7 * a / 6 + 37 / 84) by ring] at r48
  have hr49D0 : (if (3 / 20) ≤ (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-13 * a / 6 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr49D1 : (if (3 / 20) ≤ (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr49D2 : (if (3 / 20) ≤ (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr49D3 : (if (3 / 20) ≤ (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r49 := rows.denseFour hD4 ![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-13 * a / 6 + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-13 * a / 6 + 37 / 84) by rfl,
        show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr49D0, hr49D1, hr49D2, hr49D3])
  rw [Fin.sum_univ_four] at r49
  simp only [windowMass,
    show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-13 * a / 6 + 37 / 84) by rfl,
    show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r49
  rw [show (-13 * a / 6 + 37 / 84) - a = (-19 * a / 6 + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r49
  have hr50D0 : (if (3 * a) ≤ (![(-5 * a - 3 * w + 1), (-7 * a / 6 + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-5 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr50D1 : (if (3 * a) ≤ (![(-5 * a - 3 * w + 1), (-7 * a / 6 + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-7 * a / 6 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr50D2 : (if (3 * a) ≤ (![(-5 * a - 3 * w + 1), (-7 * a / 6 + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r50 := rows.denseThree hD ![(-5 * a - 3 * w + 1), (-7 * a / 6 + 37 / 84), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-5 * a - 3 * w + 1) + (-7 * a / 6 + 37 / 84) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_three,
        show (![(-5 * a - 3 * w + 1), (-7 * a / 6 + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
        show (![(-5 * a - 3 * w + 1), (-7 * a / 6 + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (-7 * a / 6 + 37 / 84) by rfl,
        show (![(-5 * a - 3 * w + 1), (-7 * a / 6 + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr50D0, hr50D1, hr50D2])
  rw [Fin.sum_univ_three] at r50
  simp only [windowMass,
    show (![(-5 * a - 3 * w + 1), (-7 * a / 6 + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
    show (![(-5 * a - 3 * w + 1), (-7 * a / 6 + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (-7 * a / 6 + 37 / 84) by rfl,
    show (![(-5 * a - 3 * w + 1), (-7 * a / 6 + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] at r50
  rw [show (-5 * a - 3 * w + 1) - a = (-6 * a - 3 * w + 1) by ring,
    show (-7 * a / 6 + 37 / 84) - a = (-13 * a / 6 + 37 / 84) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring] at r50
  have hr51D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr51D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr51D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r51 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr51D0, hr51D1, hr51D2])
  rw [Fin.sum_univ_three] at r51
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] at r51
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r51
  have r52 := rows.repeated 1 (7 * a / 4) (4 * a + w) (3 * a / 4) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num) (by rw [show (7 * a / 4) - a = (3 * a / 4) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (7 * a / 4) (4 * a + w) (3 * a / 4) = (37 * a / 8 + w - 1 / 2) by
    unfold repeatedSlotCost; norm_num; ring] at r52
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r52
  rw [show (7 * a / 4) - a = (3 * a / 4) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring,
    max_eq_left (show (37 * a / 8 + w - 1 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])),
    zero_div,
    add_zero] at r52
  have hr53D0 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr53D1 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr53D2 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (2 * a - w + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr53D3 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r53 := rows.denseFour hD4 ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (2 * a - w + 5 / 42) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a - w + 5 / 42) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr53D0, hr53D1, hr53D2, hr53D3])
  rw [Fin.sum_univ_four] at r53
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a - w + 5 / 42) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r53
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a - w + 5 / 42) - a = (a - w + 5 / 42) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r53
  have hr54D0 : (if (3 / 20) ≤ (![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-4 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr54D1 : (if (3 / 20) ≤ (![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr54D2 : (if (3 / 20) ≤ (![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr54D3 : (if (3 / 20) ≤ (![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (9 * a + 3 * w - 37 / 42) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r54 := rows.denseFour hD4 ![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-4 * a - 3 * w + 1) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (9 * a + 3 * w - 37 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)] : Fin 4 → ℝ) 0 = (-4 * a - 3 * w + 1) by rfl,
        show (![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)] : Fin 4 → ℝ) 3 = (9 * a + 3 * w - 37 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr54D0, hr54D1, hr54D2, hr54D3])
  rw [Fin.sum_univ_four] at r54
  simp only [windowMass,
    show (![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)] : Fin 4 → ℝ) 0 = (-4 * a - 3 * w + 1) by rfl,
    show (![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-4 * a - 3 * w + 1), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (9 * a + 3 * w - 37 / 42)] : Fin 4 → ℝ) 3 = (9 * a + 3 * w - 37 / 42) by rfl] at r54
  rw [show (-4 * a - 3 * w + 1) - a = (-5 * a - 3 * w + 1) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (9 * a + 3 * w - 37 / 42) - a = (8 * a + 3 * w - 37 / 42) by ring] at r54
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (50485044522706681 / 87199789209873296 : ℝ) * r0 +
      (50485044522706681 / 87199789209873296 : ℝ) * r1 +
      (50485044522706681 / 87199789209873296 : ℝ) * r2 +
      (50485044522706681 / 87199789209873296 : ℝ) * r3 +
      (50485044522706681 / 87199789209873296 : ℝ) * r4 +
      (50485044522706681 / 87199789209873296 : ℝ) * r5 +
      (50485044522706681 / 87199789209873296 : ℝ) * r6 +
      (50485044522706681 / 87199789209873296 : ℝ) * r7 +
      (50485044522706681 / 87199789209873296 : ℝ) * r8 +
      (50485044522706681 / 87199789209873296 : ℝ) * r9 +
      (50485044522706681 / 87199789209873296 : ℝ) * r10 +
      (50485044522706681 / 87199789209873296 : ℝ) * r11 +
      (50485044522706681 / 87199789209873296 : ℝ) * r12 +
      (50485044522706681 / 87199789209873296 : ℝ) * r13 +
      (50485044522706681 / 87199789209873296 : ℝ) * r14 +
      (50485044522706681 / 87199789209873296 : ℝ) * r15 +
      (7647799558239701 / 15854507129067872 : ℝ) * r16 +
      (26755600700159997 / 174399578419746592 : ℝ) * r17 +
      (28685097220238357 / 87199789209873296 : ℝ) * r18 +
      (28685097220238357 / 87199789209873296 : ℝ) * r19 +
      (28685097220238357 / 87199789209873296 : ℝ) * r20 +
      (28685097220238357 / 87199789209873296 : ℝ) * r21 +
      (28685097220238357 / 87199789209873296 : ℝ) * r22 +
      (39585070871472519 / 87199789209873296 : ℝ) * r23 +
      (39585070871472519 / 87199789209873296 : ℝ) * r24 +
      (3 / 8 : ℝ) * r25 +
      (5944320253542489 / 174399578419746592 : ℝ) * r26 +
      (3 / 16 : ℝ) * r27 +
      (26755600700159997 / 174399578419746592 : ℝ) * r28 +
      (1 / 16 : ℝ) * r29 +
      (1 / 16 : ℝ) * r30 +
      (1 / 16 : ℝ) * r31 +
      (1 / 8 : ℝ) * r32 +
      (3 / 16 : ℝ) * r33 +
      (1 / 4 : ℝ) * r34 +
      (1 / 4 : ℝ) * r35 +
      (1 / 4 : ℝ) * r36 +
      (1 / 4 : ℝ) * r37 +
      (1 / 4 : ℝ) * r38 +
      (70355495305096645 / 174399578419746592 : ℝ) * r39 +
      (1 / 16 : ℝ) * r40 +
      (28685097220238357 / 87199789209873296 : ℝ) * r41 +
      (1 / 8 : ℝ) * r42 +
      (3 / 8 : ℝ) * r43 +
      (50485044522706681 / 87199789209873296 : ℝ) * r44 +
      (-39585070871472519 / 87199789209873296 : ℝ) * r45 +
      (3 / 8 : ℝ) * r46 +
      (104044083114649947 / 348799156839493184 : ℝ) * r47 +
      (1 / 16 : ℝ) * r48 +
      (16844293904776651 / 174399578419746592 : ℝ) * r49 +
      (1 / 16 : ℝ) * r50 +
      (1 / 6 : ℝ) * r51 +
      (26755600700159997 / 348799156839493184 : ℝ) * r52 +
      (26755600700159997 / 174399578419746592 : ℝ) * r53 +
      (1 / 8 : ℝ) * r54
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_44 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-333229043120626195778202349 * a / 159545990757733372791382 - 199731904632046839785427349 * p / 79772995378866686395691 + 471567991767616233066640451 * w / 638183963030933491165528 + 3123938971300992217660759835 / 17869150964866137752634784)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (-6 * a - 5 * w + 1) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := hL4 (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (-8 * a - 2 * w + 1) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL4 (-a + 6 / 25) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := hL4 (19 * a / 12) (3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 := hL (3 / 20) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r22 := hL (5 * a / 3) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r23 := hL (-9 * a + 1) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r24 := clipped_slope rows.monotone hL4 (5 * a - 9 / 28) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (5 / 18) * ((-a + 6 / 25) - (5 * a - 9 / 28)) = (-5 * a / 3 + 131 / 840) by ring] at r24
  rw [max_eq_right (show 0 ≤ (-5 * a / 3 + 131 / 840) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r24
  have r25 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r27 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r28 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r28
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r0 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r1 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r2 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r3 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r4 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r5 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r6 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r7 +
      (575760663495178888658509620 / 877502949167533550352601 : ℝ) * r8 +
      (1622167790406503882531543820 / 877502949167533550352601 : ℝ) * r9 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r10 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r11 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r12 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r13 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r14 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r15 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r16 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r17 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r18 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r19 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r20 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r21 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r22 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r23 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r24 +
      (199811677627425706471823040 / 79772995378866686395691 : ℝ) * r25 +
      (-199811677627425706471823040 / 79772995378866686395691 : ℝ) * r26 +
      (1 : ℝ) * r27 +
      (1 : ℝ) * r28
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_45 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-65 * a / 992 - 65 * p / 496 - 65 * w / 3968 + 19069 / 166656)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (-6 * a - 5 * w + 1) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (-8 * a - 2 * w + 1) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (17 * a / 12) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := rows.purity (2 * w) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 := hL (5 * a / 3) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r22 := hL (-9 * a + 1) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r23 := hL (-13 * a / 6 + 37 / 84) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r24 := hL (-6 * a - 3 * w + 1) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 := hL (31 * a / 12) (-25 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 := hL (-25 * a / 12 + 37 / 84) (8 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r27 := hL (8 * a / 3) (-8 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r28 := hL (-8 * a + 1) (2 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r29 := hL (2 * a + w) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r30 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r31 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (3 / 8) * ((19 * a / 12) - (5 * a - 9 / 28)) = (-41 * a / 32 + 27 / 224) by ring] at r31
  rw [max_eq_right (show 0 ≤ (-41 * a / 32 + 27 / 224) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r31
  have r32 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r33 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r34 := rows.pure (-13 * a / 6 + 37 / 84) (-a + 37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  simp only [windowMass] at r34
  rw [show (-13 * a / 6 + 37 / 84) - a = (-19 * a / 6 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r34
  have r35 := rows.pure (-6 * a - 3 * w + 1) (3 * a + w) (4 * a + w)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  simp only [windowMass] at r35
  rw [show (-6 * a - 3 * w + 1) - a = (-7 * a - 3 * w + 1) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r35
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (561 / 496 : ℝ) * r0 +
      (561 / 496 : ℝ) * r1 +
      (561 / 496 : ℝ) * r2 +
      (561 / 496 : ℝ) * r3 +
      (561 / 496 : ℝ) * r4 +
      (561 / 496 : ℝ) * r5 +
      (561 / 496 : ℝ) * r6 +
      (561 / 496 : ℝ) * r7 +
      (561 / 496 : ℝ) * r8 +
      (561 / 496 : ℝ) * r9 +
      (561 / 496 : ℝ) * r10 +
      (561 / 496 : ℝ) * r11 +
      (561 / 496 : ℝ) * r12 +
      (561 / 496 : ℝ) * r13 +
      (561 / 496 : ℝ) * r14 +
      (561 / 496 : ℝ) * r15 +
      (561 / 496 : ℝ) * r16 +
      (117 / 496 : ℝ) * r17 +
      (13 / 124 : ℝ) * r18 +
      (65 / 496 : ℝ) * r19 +
      (65 / 496 : ℝ) * r20 +
      (65 / 496 : ℝ) * r21 +
      (65 / 496 : ℝ) * r22 +
      (111 / 124 : ℝ) * r23 +
      (1 : ℝ) * r24 +
      (1 : ℝ) * r25 +
      (1 : ℝ) * r26 +
      (1 : ℝ) * r27 +
      (1 : ℝ) * r28 +
      (111 / 124 : ℝ) * r29 +
      (13 / 124 : ℝ) * r30 +
      (65 / 496 : ℝ) * r31 +
      (561 / 496 : ℝ) * r32 +
      (-65 / 496 : ℝ) * r33 +
      (111 / 124 : ℝ) * r34 +
      (13 / 124 : ℝ) * r35
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_46 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-65 * a / 992 - 65 * p / 496 - 65 * w / 3968 + 19069 / 166656)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (-6 * a - 5 * w + 1) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (-8 * a - 2 * w + 1) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (17 * a / 12) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := rows.purity (2 * w) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 := hL (5 * a / 3) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r22 := hL (-9 * a + 1) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r23 := hL (-13 * a / 6 + 37 / 84) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r24 := hL (-6 * a - 3 * w + 1) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 := hL (31 * a / 12) (-25 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 := hL (-25 * a / 12 + 37 / 84) (8 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r27 := hL (8 * a / 3) (-8 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r28 := hL (-8 * a + 1) (2 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r29 := hL (2 * a + w) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r30 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r31 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (3 / 8) * ((19 * a / 12) - (5 * a - 9 / 28)) = (-41 * a / 32 + 27 / 224) by ring] at r31
  rw [max_eq_right (show 0 ≤ (-41 * a / 32 + 27 / 224) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r31
  have r32 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r33 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r34 := rows.pure (-13 * a / 6 + 37 / 84) (-a + 37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  simp only [windowMass] at r34
  rw [show (-13 * a / 6 + 37 / 84) - a = (-19 * a / 6 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r34
  have r35 := rows.pure (-6 * a - 3 * w + 1) (3 * a + w) (4 * a + w)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  simp only [windowMass] at r35
  rw [show (-6 * a - 3 * w + 1) - a = (-7 * a - 3 * w + 1) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r35
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (561 / 496 : ℝ) * r0 +
      (561 / 496 : ℝ) * r1 +
      (561 / 496 : ℝ) * r2 +
      (561 / 496 : ℝ) * r3 +
      (561 / 496 : ℝ) * r4 +
      (561 / 496 : ℝ) * r5 +
      (561 / 496 : ℝ) * r6 +
      (561 / 496 : ℝ) * r7 +
      (561 / 496 : ℝ) * r8 +
      (561 / 496 : ℝ) * r9 +
      (561 / 496 : ℝ) * r10 +
      (561 / 496 : ℝ) * r11 +
      (561 / 496 : ℝ) * r12 +
      (561 / 496 : ℝ) * r13 +
      (561 / 496 : ℝ) * r14 +
      (561 / 496 : ℝ) * r15 +
      (561 / 496 : ℝ) * r16 +
      (117 / 496 : ℝ) * r17 +
      (13 / 124 : ℝ) * r18 +
      (65 / 496 : ℝ) * r19 +
      (65 / 496 : ℝ) * r20 +
      (65 / 496 : ℝ) * r21 +
      (65 / 496 : ℝ) * r22 +
      (111 / 124 : ℝ) * r23 +
      (1 : ℝ) * r24 +
      (1 : ℝ) * r25 +
      (1 : ℝ) * r26 +
      (1 : ℝ) * r27 +
      (1 : ℝ) * r28 +
      (111 / 124 : ℝ) * r29 +
      (13 / 124 : ℝ) * r30 +
      (65 / 496 : ℝ) * r31 +
      (561 / 496 : ℝ) * r32 +
      (-65 / 496 : ℝ) * r33 +
      (111 / 124 : ℝ) * r34 +
      (13 / 124 : ℝ) * r35
  exact hbound.trans hcost

end O2LeftFiveCertificatesCell02

end Erdos361.Row6
