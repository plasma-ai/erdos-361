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


namespace O2LeftFiveCertificatesCell01

theorem left_five_leaf_82 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2]

theorem left_five_leaf_83 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2]

theorem left_five_leaf_84 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2]

theorem left_five_leaf_85 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2]

theorem left_five_leaf_86 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (_hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2]

theorem left_five_leaf_87 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2]

theorem left_five_leaf_88 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_89 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (a / 5 + p - w / 5 + 37 / 420)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r0 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r1 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r2 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have hr3D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr3D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr3D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r3 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr3D0, hr3D1, hr3D2])
  rw [Fin.sum_univ_three] at r3
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r3
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r3
  have hr4D0 : (if (2 * a) ≤ (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr4D1 : (if (2 * a) ≤ (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr4D2 : (if (2 * a) ≤ (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r4 := rows.denseThree hD ![(2 * a + w), (3 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (2 * a + w) + (3 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + w) by rfl,
        show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
        show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr4D0, hr4D1, hr4D2])
  rw [Fin.sum_univ_three] at r4
  simp only [windowMass,
    show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + w) by rfl,
    show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
    show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r4
  rw [show (2 * a + w) - a = (a + w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r4
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 5 : ℝ) * r0 +
      (1 / 5 : ℝ) * r1 +
      (4 / 5 : ℝ) * r2 +
      (4 / 5 : ℝ) * r3 +
      (1 / 5 : ℝ) * r4
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_90 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-38807 * a / 43312 + 889 * w / 346496 + 5511043 / 29105664)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r0 := rows.purity (-15 * a / 4 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r1 := rows.purity (-6 * a - 5 * w + 1) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r2 := rows.purity (-10 * a / 3 + 37 / 84) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r3 := rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r4 := hL (5 * a - 9 / 28) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r5 := hL (-19 * a / 6 + 37 / 84) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r6 := hL (-37 * a / 12 + 37 / 84) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r7 := hL (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r8 := clipped_slope rows.monotone rows.purity (a) (-15 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-15 * a / 4 + 37 / 84) - (a)) = (-19 * a / 32 + 37 / 672) by ring] at r8
  rw [max_eq_left (show (-19 * a / 32 + 37 / 672) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r8
  have r9 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-8 * a - 2 * w + 1)) = (7 * a / 12 + w / 4 - 47 / 672) by ring] at r9
  rw [max_eq_right (show 0 ≤ (7 * a / 12 + w / 4 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r9
  have r10 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r11 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r12 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have hr13D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr13D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr13D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r13 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr13D0, hr13D1, hr13D2])
  rw [Fin.sum_univ_three] at r13
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r13
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r13
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (1 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (1 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (129047 / 129936 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (1 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (-889 / 129936 : ℝ) * r11 +
      (889 / 129936 : ℝ) * r12 +
      (1 : ℝ) * r13
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_91 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (95477219 * a / 231719200 + 889 * w / 346496 + 5298248233 / 77857651200)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r0 := rows.purity (-15 * a / 4 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r1 := rows.purity (a) (-9 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r2 := rows.purity (-9 * a - w + 1) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r3 := rows.purity (-11 * a / 3 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r4 := rows.purity (-43 * a / 12 + 37 / 84) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r5 := rows.purity (-10 * a / 3 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r6 := rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r7 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r8 := hL (19 * a / 12) (3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r9 := hL (3 / 20) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r10 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r11 := hL (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r12 := clipped_slope rows.monotone rows.purity (a) (-15 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-15 * a / 4 + 37 / 84) - (a)) = (-19 * a / 32 + 37 / 672) by ring] at r12
  rw [max_eq_left (show (-19 * a / 32 + 37 / 672) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r12
  have r13 := clipped_slope rows.monotone rows.purity (13 * a / 12) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-11 * a / 3 + 37 / 84) - (13 * a / 12)) = (-19 * a / 32 + 37 / 672) by ring] at r13
  rw [max_eq_left (show (-19 * a / 32 + 37 / 672) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r13
  have r14 := clipped_slope rows.monotone rows.purity (7 * a / 6) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (7 * a / 6)) = (-19 * a / 32 + 37 / 672) by ring] at r14
  rw [max_eq_left (show (-19 * a / 32 + 37 / 672) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r14
  have r15 := clipped_slope rows.monotone rows.purity (-7 * a / 2 + 37 / 84) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-8 * a - 2 * w + 1) - (-7 * a / 2 + 37 / 84)) = (-9 * a / 16 - w / 4 + 47 / 672) by ring] at r15
  rw [max_eq_right (show 0 ≤ (-9 * a / 16 - w / 4 + 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r15
  have r16 := clipped_slope rows.monotone rows.purity (3 * a / 2) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-13 * a / 4 + 37 / 84) - (3 * a / 2)) = (-19 * a / 32 + 37 / 672) by ring] at r16
  rw [max_eq_left (show (-19 * a / 32 + 37 / 672) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r16
  have r17 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-8 * a - 2 * w + 1)) = (7 * a / 12 + w / 4 - 47 / 672) by ring] at r17
  rw [max_eq_right (show 0 ≤ (7 * a / 12 + w / 4 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r17
  have r18 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r19 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r20 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have hr21D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr21D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr21D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have r21 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr21D0, hr21D1, hr21D2])
  rw [Fin.sum_univ_three] at r21
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r21
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r21
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (5893 / 8025 : ℝ) * r0 +
      (2132 / 8025 : ℝ) * r1 +
      (2132 / 8025 : ℝ) * r2 +
      (5893 / 8025 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (1 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (129047 / 129936 : ℝ) * r11 +
      (5893 / 8025 : ℝ) * r12 +
      (5893 / 8025 : ℝ) * r13 +
      (5893 / 8025 : ℝ) * r14 +
      (1 : ℝ) * r15 +
      (1 : ℝ) * r16 +
      (1 : ℝ) * r17 +
      (1 : ℝ) * r18 +
      (-889 / 129936 : ℝ) * r19 +
      (889 / 129936 : ℝ) * r20 +
      (1 : ℝ) * r21
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_92 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (58753 * a / 1251900 + 224108 / 2190825)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r0 := rows.purity (a) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r1 := rows.purity (-6 * a - 5 * w + 1) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r2 := rows.purity (-8 * a - 2 * w + 1) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r3 := rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r4 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r5 := hL4 (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r6 := hL4 (19 * a / 12) (3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r7 := hL (3 / 20) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r8 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r9 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r10 := clipped_slope rows.monotone rows.purity (3 * a / 2) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-13 * a / 4 + 37 / 84) - (3 * a / 2)) = (-19 * a / 32 + 37 / 672) by ring] at r10
  rw [max_eq_left (show (-19 * a / 32 + 37 / 672) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r10
  have r11 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r12 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r13 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r15 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  simp only [windowMass] at r15
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])),
    add_zero] at r15
  have r16 := rows.repeated 1 (a + w) (37 / 84) (w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by norm_num) (by rw [show (a + w) - a = (w) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (a + w) (37 / 84) (w) = (-a / 2 + 3 * w / 2 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r16
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r16
  rw [show (a + w) - a = (w) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (-a / 2 + 3 * w / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])),
    zero_div,
    add_zero] at r16
  have hr17D0 : (if (6 / 25) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr17D1 : (if (6 / 25) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr17D2 : (if (6 / 25) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr17D0, hr17D1, hr17D2])
  rw [Fin.sum_univ_three] at r17
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] at r17
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r17
  have hr18D0 : (if (6 / 25) ≤ (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr18D1 : (if (6 / 25) ≤ (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr18D2 : (if (6 / 25) ≤ (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r18 := rows.denseThree hD ![(2 * a + w), (3 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (2 * a + w) + (3 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + w) by rfl,
        show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
        show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr18D0, hr18D1, hr18D2])
  rw [Fin.sum_univ_three] at r18
  simp only [windowMass,
    show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + w) by rfl,
    show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
    show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r18
  rw [show (2 * a + w) - a = (a + w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r18
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (8 / 13 : ℝ) * r0 +
      (8 / 13 : ℝ) * r1 +
      (8 / 13 : ℝ) * r2 +
      (39032 / 104325 : ℝ) * r3 +
      (1936 / 8025 : ℝ) * r4 +
      (8 / 13 : ℝ) * r5 +
      (8 / 13 : ℝ) * r6 +
      (8 / 13 : ℝ) * r7 +
      (8 / 13 : ℝ) * r8 +
      (3 / 13 : ℝ) * r9 +
      (39032 / 104325 : ℝ) * r10 +
      (5 / 13 : ℝ) * r11 +
      (8 / 13 : ℝ) * r12 +
      (-10 / 13 : ℝ) * r13 +
      (10 / 13 : ℝ) * r14 +
      (5 / 13 : ℝ) * r15 +
      (5 / 13 : ℝ) * r16 +
      (10 / 39 : ℝ) * r17 +
      (3 / 13 : ℝ) * r18
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_93 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (37 * a / 49 + 5 * w / 49 + 59 / 2058) +
      (8 / 49) * max 0 (-7 * a / 24 - 5 * w / 8 + 47 / 672)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r1 := rows.purity (-6 * a - 5 * w + 1) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r2 := rows.purity (-10 * a / 3 + 37 / 84) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r3 := rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r4 : P (-3 * a + 37 / 84) ≤ P (-9 * a + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r5 : P (-9 * a + 1) ≤ P (11 * a / 6) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r6 : P (11 * a / 6) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r7 : P (-17 * a / 6 + 37 / 84) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r8 : P (2 * a + 2 * w) ≤ P (7 * a - 9 / 28) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r9 := rows.lip (-4 * a - 3 * w + 1) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r10 := clipped_slope rows.monotone hL (2 * a) (-11 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (3 / 8) * ((-11 * a / 4 + 37 / 84) - (2 * a)) = (-57 * a / 32 + 37 / 224) by ring] at r10
  rw [max_eq_left (show (-57 * a / 32 + 37 / 224) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r10
  have r11 := rows.clipped (8 * a - 9 / 28) (-4 * a - 3 * w + 1)
  rw [show (-4 * a - 3 * w + 1) - (8 * a - 9 / 28) = (-12 * a - 3 * w + 37 / 28) by ring] at r11
  rw [max_eq_right (show 0 ≤ (-12 * a - 3 * w + 37 / 28) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r11
  have r12 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-8 * a - 2 * w + 1)) = (7 * a / 12 + w / 4 - 47 / 672) by ring] at r12
  rw [max_eq_right (show 0 ≤ (7 * a / 12 + w / 4 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r12
  have r13 := clipped_slope rows.monotone rows.purity (-11 * a / 3 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-6 * a - 5 * w + 1) - (-11 * a / 3 + 37 / 84)) = (-7 * a / 24 - 5 * w / 8 + 47 / 672) by ring] at r13
  have r14 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r15 := rows.zero (-4 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r16 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r17 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r18 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r19 := rows.repeated 1 (a + w) (37 / 84) (w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by norm_num) (by rw [show (a + w) - a = (w) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (a + w) (37 / 84) (w) = (-a / 2 + 3 * w / 2 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r19
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r19
  rw [show (a + w) - a = (w) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (-a / 2 + 3 * w / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])),
    zero_div,
    add_zero] at r19
  have hr20D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr20D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr20D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r20 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr20D0, hr20D1, hr20D2])
  rw [Fin.sum_univ_three] at r20
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] at r20
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r20
  have r21 := rows.growthTwo
  have hr22D0 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr22D1 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr22D2 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr22D3 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (7 * a - 9 / 28) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r22 := rows.denseFour hD4 ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (7 * a - 9 / 28) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (7 * a - 9 / 28) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr22D0, hr22D1, hr22D2, hr22D3])
  rw [Fin.sum_univ_four] at r22
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (7 * a - 9 / 28) by rfl] at r22
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (7 * a - 9 / 28) - a = (6 * a - 9 / 28) by ring] at r22
  have hr23D0 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr23D1 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr23D2 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr23D3 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (6 * a - 9 / 28) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r23 := rows.denseFour hD4 ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) + (6 * a - 9 / 28) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (6 * a - 9 / 28) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr23D0, hr23D1, hr23D2, hr23D3])
  rw [Fin.sum_univ_four] at r23
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (6 * a - 9 / 28) by rfl] at r23
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (6 * a - 9 / 28) - a = (5 * a - 9 / 28) by ring] at r23
  have hr24D0 : (if (3 / 20) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-3 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr24D1 : (if (3 / 20) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr24D2 : (if (3 / 20) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr24D3 : (if (3 / 20) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (8 * a - 9 / 28) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r24 := rows.denseFour hD4 ![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (-3 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (8 * a - 9 / 28) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (8 * a - 9 / 28) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr24D0, hr24D1, hr24D2, hr24D3])
  rw [Fin.sum_univ_four] at r24
  simp only [windowMass,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (8 * a - 9 / 28) by rfl] at r24
  rw [show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (8 * a - 9 / 28) - a = (7 * a - 9 / 28) by ring] at r24
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (8 / 49 : ℝ) * r0 +
      (8 / 49 : ℝ) * r1 +
      (8 / 49 : ℝ) * r2 +
      (8 / 49 : ℝ) * r3 +
      (5 / 49 : ℝ) * r4 +
      (5 / 49 : ℝ) * r5 +
      (5 / 49 : ℝ) * r6 +
      (5 / 49 : ℝ) * r7 +
      (5 / 49 : ℝ) * r8 +
      (3 / 49 : ℝ) * r9 +
      (5 / 49 : ℝ) * r10 +
      (3 / 49 : ℝ) * r11 +
      (8 / 49 : ℝ) * r12 +
      (8 / 49 : ℝ) * r13 +
      (23 / 49 : ℝ) * r14 +
      (3 / 49 : ℝ) * r15 +
      (8 / 49 : ℝ) * r16 +
      (-23 / 49 : ℝ) * r17 +
      (38 / 49 : ℝ) * r18 +
      (23 / 49 : ℝ) * r19 +
      (38 / 147 : ℝ) * r20 +
      (5 / 49 : ℝ) * r21 +
      (8 / 49 : ℝ) * r22 +
      (8 / 49 : ℝ) * r23 +
      (3 / 49 : ℝ) * r24
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_94 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r0 := rows.purity (a) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r1 := rows.purity (-6 * a - 5 * w + 1) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r2 := rows.purity (-10 * a / 3 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r3 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r4 := hL4 (5 * a - 9 / 28) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r5 := hL4 (-19 * a / 6 + 37 / 84) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r6 := hL4 (-a + 6 / 25) (3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r7 := hL (3 / 20) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r8 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r9 := hL (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r10 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-8 * a - 2 * w + 1)) = (7 * a / 12 + w / 4 - 47 / 672) by ring] at r10
  rw [max_eq_right (show 0 ≤ (7 * a / 12 + w / 4 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r10
  have r11 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r12 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r13 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r15 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  simp only [windowMass] at r15
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])),
    add_zero] at r15
  have r16 := rows.repeated 1 (a + w) (37 / 84) (w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by norm_num) (by rw [show (a + w) - a = (w) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (a + w) (37 / 84) (w) = (-a / 2 + 3 * w / 2 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r16
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r16
  rw [show (a + w) - a = (w) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (-a / 2 + 3 * w / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])),
    zero_div,
    add_zero] at r16
  have hr17D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr17D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr17D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr17D0, hr17D1, hr17D2])
  rw [Fin.sum_univ_three] at r17
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] at r17
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r17
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 2 : ℝ) * r0 +
      (1 / 2 : ℝ) * r1 +
      (1 / 2 : ℝ) * r2 +
      (1 / 2 : ℝ) * r3 +
      (1 / 2 : ℝ) * r4 +
      (1 / 2 : ℝ) * r5 +
      (1 / 2 : ℝ) * r6 +
      (1 / 2 : ℝ) * r7 +
      (1 / 2 : ℝ) * r8 +
      (1 / 2 : ℝ) * r9 +
      (1 / 2 : ℝ) * r10 +
      (1 / 2 : ℝ) * r11 +
      (1 / 2 : ℝ) * r12 +
      (-1 / 2 : ℝ) * r13 +
      (1 / 2 : ℝ) * r14 +
      (1 / 2 : ℝ) * r15 +
      (1 / 2 : ℝ) * r16 +
      (1 / 3 : ℝ) * r17
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_95 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-37 * a / 78 + 55 / 364)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r0 := rows.purity (a) (-9 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r1 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r2 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r3 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r4 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r5 := rows.purity (-8 * a - 2 * w + 1) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r6 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r7 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r8 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r9 := rows.purity (17 * a / 12) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r10 := rows.purity (2 * w) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r11 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r12 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r13 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r14 := hL (5 * a - 9 / 28) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r15 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r16 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r17 := hL (-6 * a - 3 * w + 1) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r18 := hL (31 * a / 12) (-25 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r19 := hL (-25 * a / 12 + 37 / 84) (8 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r20 := hL (8 * a / 3) (2 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r21 : P (-2 * a + 37 / 84) ≤ P (11 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r22 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r23 := clipped_slope rows.monotone rows.purity (-43 * a / 12 + 37 / 84) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-7 * a / 2 + 37 / 84) - (-43 * a / 12 + 37 / 84)) = (a / 96) by ring] at r23
  rw [max_eq_right (show 0 ≤ (a / 96) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r23
  have r24 := clipped_slope rows.monotone hL (-19 * a / 6 + 37 / 84) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (3 / 8) * ((-37 * a / 12 + 37 / 84) - (-19 * a / 6 + 37 / 84)) = (a / 32) by ring] at r24
  rw [max_eq_right (show 0 ≤ (a / 32) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r24
  have r25 := clipped_slope rows.monotone rows.purity (-9 * a - w + 1) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((13 * a / 12) - (-9 * a - w + 1)) = (121 * a / 96 + w / 8 - 1 / 8) by ring] at r25
  rw [max_eq_right (show 0 ≤ (121 * a / 96 + w / 8 - 1 / 8) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r25
  have r26 := rows.zero (3 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r27 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r28 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r29 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r30 := rows.pure (-6 * a - 3 * w + 1) (3 * a + w) (4 * a + w)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  simp only [windowMass] at r30
  rw [show (-6 * a - 3 * w + 1) - a = (-7 * a - 3 * w + 1) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r30
  have r31 := rows.pair (11 * a / 4) (11 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  simp only [windowMass] at r31
  rw [show (11 * a / 4) + (11 * a / 4) - (1 + a) / 2 = (5 * a - 1 / 2) by ring,
    show (11 * a / 4) - a = (7 * a / 4) by ring,
    max_eq_left (show (5 * a - 1 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])),
    add_zero] at r31
  have r32 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  simp only [windowMass] at r32
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])),
    add_zero] at r32
  have r33 := rows.repeated 1 (7 * a / 4) (37 / 84) (3 * a / 4) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by norm_num) (by rw [show (7 * a / 4) - a = (3 * a / 4) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (7 * a / 4) (37 / 84) (3 * a / 4) = (5 * a / 8 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r33
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r33
  rw [show (7 * a / 4) - a = (3 * a / 4) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (5 * a / 8 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])),
    zero_div,
    add_zero] at r33
  have hr34D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr34D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr34D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r34 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr34D0, hr34D1, hr34D2])
  rw [Fin.sum_univ_three] at r34
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] at r34
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r34
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (8 / 13 : ℝ) * r0 +
      (8 / 13 : ℝ) * r1 +
      (8 / 13 : ℝ) * r2 +
      (8 / 13 : ℝ) * r3 +
      (8 / 13 : ℝ) * r4 +
      (8 / 13 : ℝ) * r5 +
      (8 / 13 : ℝ) * r6 +
      (8 / 13 : ℝ) * r7 +
      (8 / 13 : ℝ) * r8 +
      (8 / 13 : ℝ) * r9 +
      (8 / 13 : ℝ) * r10 +
      (8 / 13 : ℝ) * r11 +
      (8 / 13 : ℝ) * r12 +
      (3 / 13 : ℝ) * r13 +
      (5 / 13 : ℝ) * r14 +
      (5 / 13 : ℝ) * r15 +
      (5 / 13 : ℝ) * r16 +
      (3 / 13 : ℝ) * r17 +
      (3 / 13 : ℝ) * r18 +
      (3 / 13 : ℝ) * r19 +
      (3 / 13 : ℝ) * r20 +
      (5 / 13 : ℝ) * r21 +
      (3 / 13 : ℝ) * r22 +
      (8 / 13 : ℝ) * r23 +
      (5 / 13 : ℝ) * r24 +
      (8 / 13 : ℝ) * r25 +
      (5 / 13 : ℝ) * r26 +
      (8 / 13 : ℝ) * r27 +
      (-5 / 13 : ℝ) * r28 +
      (5 / 13 : ℝ) * r29 +
      (3 / 13 : ℝ) * r30 +
      (5 / 26 : ℝ) * r31 +
      (5 / 26 : ℝ) * r32 +
      (5 / 13 : ℝ) * r33 +
      (10 / 39 : ℝ) * r34
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_96 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD4 : T7.DenseBelow P (5 / 18) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-193223 * a / 444800 - 7007 * p / 13900 - 7007 * w / 111200 + 29447 / 186816) +
      (1423 / 13900) * max 0 (-23 * a / 16 - 9 * w / 8 + 47 / 224)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-9 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r1 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r2 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r3 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r4 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r5 := rows.purity (-8 * a - 2 * w + 1) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r6 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r7 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r8 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r9 := rows.purity (17 * a / 12) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r10 := rows.purity (2 * w) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r11 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r12 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r13 := hL (5 * a - 9 / 28) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r14 := hL (-3 * a + 37 / 84) (7 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r15 : P (7 * a / 4) ≤ P (-9 * a + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r16 : P (-9 * a + 1) ≤ P (-6 * a - 4 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r17 : P (-6 * a - 4 * w + 1) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r18 : P (-17 * a / 6 + 37 / 84) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r19 : P (23 * a / 12) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r20 : P (-11 * a / 4 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r21 := hL (5 * a / 2) (-a / 2 + 47 / 168) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r22 := hL (-a / 2 + 47 / 168) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r23 := hL (-25 * a / 12 + 37 / 84) (8 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r24 := hL (8 * a / 3) (2 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r25 := hL (2 * a + w) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r26 := hL (-2 * a + 37 / 84) (11 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r27 : P (11 * a / 4) ≤ P (-8 * a + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r28 : P (-a + 37 / 84) ≤ P (15 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r29 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r30 := clipped_slope rows.monotone rows.purity (-43 * a / 12 + 37 / 84) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-7 * a / 2 + 37 / 84) - (-43 * a / 12 + 37 / 84)) = (a / 96) by ring] at r30
  rw [max_eq_right (show 0 ≤ (a / 96) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r30
  have r31 := clipped_slope rows.monotone rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((5 * a - 9 / 28) - (-13 * a / 4 + 37 / 84)) = (33 * a / 32 - 2 / 21) by ring] at r31
  rw [max_eq_right (show 0 ≤ (33 * a / 32 - 2 / 21) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r31
  have r32 := clipped_slope rows.monotone hL (-19 * a / 6 + 37 / 84) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (3 / 8) * ((-7 * a - 3 * w + 1) - (-19 * a / 6 + 37 / 84)) = (-23 * a / 16 - 9 * w / 8 + 47 / 224) by ring] at r32
  have r33 := clipped_slope rows.monotone rows.purity (-9 * a - w + 1) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((13 * a / 12) - (-9 * a - w + 1)) = (121 * a / 96 + w / 8 - 1 / 8) by ring] at r33
  rw [max_eq_right (show 0 ≤ (121 * a / 96 + w / 8 - 1 / 8) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r33
  have r34 := clipped_slope rows.monotone hL (-6 * a - 3 * w + 1) (-25 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (3 / 8) * ((-25 * a / 12 + 37 / 84) - (-6 * a - 3 * w + 1)) = (47 * a / 32 + 9 * w / 8 - 47 / 224) by ring] at r34
  rw [max_eq_right (show 0 ≤ (47 * a / 32 + 9 * w / 8 - 47 / 224) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r34
  have r35 := rows.zero (3 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r36 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r37 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r38 := rows.repeated 1 (7 * a / 4) (37 / 84) (3 * a / 4) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by norm_num) (by rw [show (7 * a / 4) - a = (3 * a / 4) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (7 * a / 4) (37 / 84) (3 * a / 4) = (5 * a / 8 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r38
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r38
  rw [show (7 * a / 4) - a = (3 * a / 4) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (5 * a / 8 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])),
    zero_div,
    add_zero] at r38
  have r39 := rows.growthTwo
  have hr40D0 : (if (2 * a) ≤ (![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-8 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr40D1 : (if (2 * a) ≤ (![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (5 * a / 2) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr40D2 : (if (2 * a) ≤ (![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr40D3 : (if (2 * a) ≤ (![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (15 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r40 := rows.denseFour hD4 ![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (-8 * a + 1) + (5 * a / 2) + (11 * a / 4) + (15 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 0 = (-8 * a + 1) by rfl,
        show (![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 1 = (5 * a / 2) by rfl,
        show (![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 2 = (11 * a / 4) by rfl,
        show (![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 3 = (15 * a / 4) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr40D0, hr40D1, hr40D2, hr40D3])
  rw [Fin.sum_univ_four] at r40
  simp only [windowMass,
    show (![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 0 = (-8 * a + 1) by rfl,
    show (![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 1 = (5 * a / 2) by rfl,
    show (![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 2 = (11 * a / 4) by rfl,
    show (![(-8 * a + 1), (5 * a / 2), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 3 = (15 * a / 4) by rfl] at r40
  rw [show (-8 * a + 1) - a = (-9 * a + 1) by ring,
    show (5 * a / 2) - a = (3 * a / 2) by ring,
    show (11 * a / 4) - a = (7 * a / 4) by ring,
    show (15 * a / 4) - a = (11 * a / 4) by ring] at r40
  have r41 := rows.pure (2 * a + 2 * w) (15 * a / 4) (15 * a / 4)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  simp only [windowMass] at r41
  rw [show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (15 * a / 4) - a = (11 * a / 4) by ring] at r41
  have hr42D0 : (if (2 * a) ≤ (![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr42D1 : (if (2 * a) ≤ (![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr42D2 : (if (2 * a) ≤ (![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have hr42D3 : (if (2 * a) ≤ (![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (15 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    exact ite_eq_left h
  have r42 := rows.denseFour hD4 ![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
    (by
      have hbudget : (a + 2 * w) + (11 * a / 4) + (11 * a / 4) + (15 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 0 = (a + 2 * w) by rfl,
        show (![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 1 = (11 * a / 4) by rfl,
        show (![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 2 = (11 * a / 4) by rfl,
        show (![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 3 = (15 * a / 4) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr42D0, hr42D1, hr42D2, hr42D3])
  rw [Fin.sum_univ_four] at r42
  simp only [windowMass,
    show (![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 0 = (a + 2 * w) by rfl,
    show (![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 1 = (11 * a / 4) by rfl,
    show (![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 2 = (11 * a / 4) by rfl,
    show (![(a + 2 * w), (11 * a / 4), (11 * a / 4), (15 * a / 4)] : Fin 4 → ℝ) 3 = (15 * a / 4) by rfl] at r42
  rw [show (a + 2 * w) - a = (2 * w) by ring,
    show (11 * a / 4) - a = (7 * a / 4) by ring,
    show (15 * a / 4) - a = (11 * a / 4) by ring] at r42
  have r43 := rows.pure (-6 * a - 3 * w + 1) (3 * a + w) (4 * a + w)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  simp only [windowMass] at r43
  rw [show (-6 * a - 3 * w + 1) - a = (-7 * a - 3 * w + 1) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r43
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (2201 / 3475 : ℝ) * r0 +
      (2201 / 3475 : ℝ) * r1 +
      (2201 / 3475 : ℝ) * r2 +
      (2201 / 3475 : ℝ) * r3 +
      (2201 / 3475 : ℝ) * r4 +
      (2201 / 3475 : ℝ) * r5 +
      (2201 / 3475 : ℝ) * r6 +
      (2201 / 3475 : ℝ) * r7 +
      (2201 / 3475 : ℝ) * r8 +
      (2201 / 3475 : ℝ) * r9 +
      (1564 / 3475 : ℝ) * r10 +
      (637 / 6950 : ℝ) * r11 +
      (3559 / 13900 : ℝ) * r12 +
      (1423 / 13900 : ℝ) * r13 +
      (637 / 13900 : ℝ) * r14 +
      (637 / 6950 : ℝ) * r15 +
      (637 / 3475 : ℝ) * r16 +
      (637 / 3475 : ℝ) * r17 +
      (637 / 3475 : ℝ) * r18 +
      (637 / 3475 : ℝ) * r19 +
      (637 / 3475 : ℝ) * r20 +
      (637 / 6950 : ℝ) * r21 +
      (637 / 6950 : ℝ) * r22 +
      (1564 / 3475 : ℝ) * r23 +
      (1564 / 3475 : ℝ) * r24 +
      (637 / 6950 : ℝ) * r25 +
      (637 / 6950 : ℝ) * r26 +
      (637 / 6950 : ℝ) * r27 +
      (4459 / 6950 : ℝ) * r28 +
      (2491 / 6950 : ℝ) * r29 +
      (2201 / 3475 : ℝ) * r30 +
      (2491 / 6950 : ℝ) * r31 +
      (1423 / 13900 : ℝ) * r32 +
      (2201 / 3475 : ℝ) * r33 +
      (1564 / 3475 : ℝ) * r34 +
      (4459 / 13900 : ℝ) * r35 +
      (2201 / 3475 : ℝ) * r36 +
      (637 / 13900 : ℝ) * r37 +
      (4459 / 13900 : ℝ) * r38 +
      (637 / 3475 : ℝ) * r39 +
      (637 / 6950 : ℝ) * r40 +
      (637 / 3475 : ℝ) * r41 +
      (637 / 3475 : ℝ) * r42 +
      (2491 / 6950 : ℝ) * r43
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_97 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hL4 : T7.SlopeUpTo P (5 / 18) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-701755 * a / 306 - 114895 * p / 17 - 701755 * w / 1224 + 34145575 / 102816)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r0 := rows.purity (a) (-9 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r1 := rows.lip (-9 * a - w + 1) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r2 := rows.purity (-9 * a - w + 1) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r3 := rows.purity (-6 * a - 5 * w + 1) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r4 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r5 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r6 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r7 := rows.purity (-8 * a - 2 * w + 1) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r8 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r9 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r10 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r11 := rows.purity (17 * a / 12) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r12 := rows.purity (2 * w) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r13 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r14 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r15 := hL4 (5 * a - 9 / 28) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r16 := hL4 (-19 * a / 6 + 37 / 84) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r17 := hL4 (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r18 := hL4 (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r19 := hL4 (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r20 := hL4 (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r21 := clipped_slope rows.monotone rows.purity (-43 * a / 12 + 37 / 84) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  rw [show (1 / 8) * ((-7 * a / 2 + 37 / 84) - (-43 * a / 12 + 37 / 84)) = (a / 96) by ring] at r21
  rw [max_eq_right (show 0 ≤ (a / 96) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]))] at r21
  have r22 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r23 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1])
  have r24 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r24
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (114912 / 17 : ℝ) * r0 +
      (11904 / 17 : ℝ) * r1 +
      (103008 / 17 : ℝ) * r2 +
      (114912 / 17 : ℝ) * r3 +
      (114912 / 17 : ℝ) * r4 +
      (114912 / 17 : ℝ) * r5 +
      (114912 / 17 : ℝ) * r6 +
      (114912 / 17 : ℝ) * r7 +
      (114912 / 17 : ℝ) * r8 +
      (114912 / 17 : ℝ) * r9 +
      (114912 / 17 : ℝ) * r10 +
      (114912 / 17 : ℝ) * r11 +
      (114912 / 17 : ℝ) * r12 +
      (114912 / 17 : ℝ) * r13 +
      (114912 / 17 : ℝ) * r14 +
      (114912 / 17 : ℝ) * r15 +
      (114912 / 17 : ℝ) * r16 +
      (114912 / 17 : ℝ) * r17 +
      (114912 / 17 : ℝ) * r18 +
      (114912 / 17 : ℝ) * r19 +
      (1 : ℝ) * r20 +
      (114912 / 17 : ℝ) * r21 +
      (114912 / 17 : ℝ) * r22 +
      (-114895 / 17 : ℝ) * r23 +
      (1 : ℝ) * r24
  exact hbound.trans hcost

end O2LeftFiveCertificatesCell01

end Erdos361.Row6
