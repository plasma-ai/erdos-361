module

public import Erdos361.Exact.EighthRampData
public import Erdos361.UpperBound.Rows.Row22.WindowCosts
public import Erdos361.UpperBound.Rows.T7.Caps
import all Erdos361.UpperBound.Rows.Row22.Tiny
import Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strictness at tiny scales on the order-eleven ramp above three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row22 Shared

/-- On each possible Lev index the remaining prefix and the mean period
have combined cost strictly below the ramp. -/
private theorem tiny_sum_lt {s m : ℝ} (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70)
    (hm₁ : tinyCenter s ≤ m) (hm₂ : m ≤ tinyCenter s + (1 / 285) / 2) :
    m + windowLev s (s - 4 * m) < (4 * s - 3 / 5) / 11 := by
  simp only [tinyCenter] at hm₁ hm₂
  let t := s - 4 * m
  let budget := (4 * s - 3 / 5) / 11 - m
  have ht₁ : 107 / 1710 ≤ t := by dsimp only [t]; linarith
  have ht₂ : t ≤ 613 / 8208 := by dsimp only [t]; linarith
  have ht : 0 < t := by linarith
  have h1 : T7.levBound t 1 < budget := by
    obtain ⟨hlo, hhi⟩ := levIndex_between (lo := 13) (hi := 15) ht zero_le_one
      (by norm_num; linarith) (by norm_num; linarith)
    unfold T7.levBound
    generalize ⌊(1 : ℝ) / t⌋₊ = k at hlo hhi ⊢
    interval_cases k <;> norm_num [t, budget] <;> linarith only [hs₁, hs₂, hm₁, hm₂]
  have h16 : t / 16 < budget := by dsimp only [t, budget]; linarith
  have h8 : T7.levBound t (7 / 20) / 8 < budget := by
    obtain ⟨hlo, hhi⟩ := levIndex_between (lo := 4) (hi := 5) ht (by norm_num : (0 : ℝ) ≤ 7 / 20)
      (by norm_num; linarith) (by norm_num; linarith)
    unfold T7.levBound
    generalize ⌊(7 / 20 : ℝ) / t⌋₊ = k at hlo hhi ⊢
    interval_cases k <;> norm_num [t, budget] <;> linarith only [hs₁, hs₂, hm₁, hm₂]
  have h9 : T7.levBound t (7 / 20) / 9 < budget := by
    have h0 := (T7.levBound_pos_le ht (show (0 : ℝ) ≤ 7 / 20 by norm_num)).1.le
    linarith only [h8, h0]
  have h11 : T7.levBound t (1 - 2 * s) / 11 < budget := by
    obtain ⟨hlo, hhi⟩ := levIndex_between (lo := 3) (hi := 3) ht (by linarith : 0 ≤ 1 - 2 * s)
      (by norm_num; linarith) (by norm_num; linarith)
    rw [T7.levBound, le_antisymm hhi hlo]
    norm_num [t, budget]
    linarith only [hs₁, hs₂, hm₁, hm₂]
  have h13 : T7.levBound t (ceilingThirteen s) / 13 < budget := by
    obtain ⟨hlo, hhi⟩ := levIndex_between (lo := 2) (hi := 3) ht
      (by unfold ceilingThirteen; linarith : 0 ≤ ceilingThirteen s)
      (by norm_num [ceilingThirteen]; linarith) (by norm_num [ceilingThirteen]; linarith)
    unfold T7.levBound
    generalize ⌊ceilingThirteen s / t⌋₊ = k at hlo hhi ⊢
    interval_cases k <;> norm_num [t, budget, ceilingThirteen] <;>
      linarith only [hs₁, hs₂, hm₁, hm₂]
  have hprefix : windowLev s t < budget := by
    simp only [windowLev, levBoundZero, ite_eq_left ht, max_eq_left (by linarith : 0 ≤ t / 16)]
    exact max_lt (max_lt (max_lt h1 h16) (max_lt h8 (max_lt h9 h13))) h11
  dsimp only [t, budget] at hprefix
  linarith only [hprefix]

/-- The adjacent periods exclude equality for least scales up to `1/285`,
including zero. -/
theorem eighth_ramp_tiny {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthRampData U S P a s)
    (hp : ∀ {C lo : ℝ} {y : ℕ → ℕ} {Y : ℝ}, (C, lo) ∈ T7.rampCells ∨ (C = 5 / 12 ∧ lo = 0) →
      lo ≤ a → IsActualPeriod U S y Y → ∀ u v, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + Y →
      u + v - 3 * Y / 2 ≤ C → windowMass P Y u + windowMass P Y v ≤ Y / 2)
    (hlev : ∀ t, P t ≤ windowLev s t) (ha₂ : a ≤ 1 / 285) : False := by
  obtain ⟨m, hm₁, hm₂, hw⟩ := T7.profile_le_of_adjacentPeriods D.hP D.hx
    (r := tinyCenter s) (h := 1 / 285) (s := s) (c := 5 / 12) D.ha ha₂
    (by unfold tinyCenter; linarith only [D.hl]) (by unfold tinyCenter; linarith only [D.hu])
    (by unfold tinyCenter; linarith only [D.hu]) (by unfold tinyCenter; linarith)
    (fun _ _ u v hy hu hv hb ht =>
      hp (C := 5 / 12) (lo := 0) (Or.inr ⟨rfl, rfl⟩) D.ha hy u v hu hv hb (by linarith only [ht]))
  linarith only [D.hm, hw, hlev (s - 4 * m), tiny_sum_lt D.hl D.hu hm₁ hm₂]

end Erdos361.Reciprocal
