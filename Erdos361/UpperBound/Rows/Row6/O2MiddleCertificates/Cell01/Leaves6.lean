module

public import Erdos361.UpperBound.Rows.Row6.O2MiddleRows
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


namespace O2MiddleCertificatesCell01

set_option maxHeartbeats 1000000 in
theorem middle_leaf_53 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : (-41 * a / 48 - w + 47 / 336) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (7 * a / 8 - 2 * p + 3 * w / 4)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r0 := hL (2 * a) (-6 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 := hL (-6 * a - 4 * w + 1) (-31 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 := hL (-31 * a / 12 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 := hL (25 * a / 12) (-5 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 := hL (-5 * a / 2 + 37 / 84) (13 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 := hL (13 * a / 6) (-29 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 := hL (-29 * a / 12 + 37 / 84) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r8
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    add_zero] at r8
  have r9 := rows.growthTwo
  have hr10D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr10D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr10D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r10 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr10D0, hr10D1, hr10D2])
  rw [Fin.sum_univ_three] at r10
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r10
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r10
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (1 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (1 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (1 / 2 : ℝ) * r8 +
      (1 : ℝ) * r9 +
      (1 : ℝ) * r10
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_54 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : (-41 * a / 48 - w + 47 / 336) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-337 * a / 108 - 457 * p / 108 + 2 * w / 9 + 37 / 84)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r0 : P (-3 * a + 37 / 84) ≤ P (-7 * a - 3 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 : P (-7 * a - 3 * w + 1) ≤ P (5 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 := hL (-19 * a / 12 + 37 / 84) (37 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 := hL (37 * a / 12) (-3 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 := hL (-3 * a / 2 + 37 / 84) (19 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 := hL (19 * a / 6) (-17 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 := hL (-17 * a / 12 + 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 : P (3 * a + w) ≤ P (-a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r9 := clipped_slope rows.monotone hL (3 * a) (-19 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [show (3 / 8) * ((-19 * a / 12 + 37 / 84) - (3 * a)) = (-55 * a / 32 + 37 / 224) by ring] at r9
  rw [max_eq_right (show 0 ≤ (-55 * a / 32 + 37 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r9
  have r10 := rows.zero (2 * a / 3) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r11 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r12 := rows.pair (-2 * a + 37 / 84) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r12
  rw [show (-2 * a + 37 / 84) + (3 * a) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_left (show (a / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    add_zero] at r12
  have r13 := rows.growthTwo
  have r14 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r14
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r14
  have r15 := rows.repeated 1 (5 * a / 3) (4 * a + w) (2 * a / 3) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by norm_num; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by norm_num) (by rw [show (5 * a / 3) - a = (2 * a / 3) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (5 * a / 3) (4 * a + w) (2 * a / 3) = (9 * a / 2 + w - 1 / 2) by
    unfold repeatedSlotCost; norm_num; ring] at r15
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r15
  rw [show (5 * a / 3) - a = (2 * a / 3) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring,
    max_eq_left (show (9 * a / 2 + w - 1 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    zero_div,
    add_zero] at r15
  have r16 := rows.pure (3 * a) (3 * a) (4 * a + w)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r16
  rw [show (3 * a) - a = (2 * a) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r16
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (37 / 108 : ℝ) * r0 +
      (37 / 108 : ℝ) * r1 +
      (44 / 27 : ℝ) * r2 +
      (44 / 27 : ℝ) * r3 +
      (44 / 27 : ℝ) * r4 +
      (44 / 27 : ℝ) * r5 +
      (44 / 27 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (44 / 27 : ℝ) * r9 +
      (37 / 108 : ℝ) * r10 +
      (71 / 108 : ℝ) * r11 +
      (1 : ℝ) * r12 +
      (44 / 27 : ℝ) * r13 +
      (1 / 3 : ℝ) * r14 +
      (37 / 108 : ℝ) * r15 +
      (17 / 54 : ℝ) * r16
  exact hbound.trans hcost

end O2MiddleCertificatesCell01

end Erdos361.Row6
