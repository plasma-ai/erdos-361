module

public import Erdos361.UpperBound.Rows.Row0.PureWindow
import Erdos361.UpperBound.Rows.Row0Ranges.FixedMiddleUpper
import Erdos361.UpperBound.Rows.Row25.High
import Erdos361.UpperBound.Rows.Row25.HighTarget
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Physical power bounds for the fixed-cutoff G38 cells -/

@[expose] public section

open Filter

namespace Erdos361.Row0Ranges

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The rank allowance bounds the total holes in a window above the large-order rate. -/
private theorem surplus_holes {Y t z v : ℝ} {h e r g : ℕ}
    (H : Row0.PureWindowBounds Y t z h e r (fun _ => False) v) (hY : 0 < Y)
    (hz : Y < h * z) (hg : h * r ≤ e + g) : e < h * r ∧
    h * ((r : ℝ) * Y - e * z) < g * Y := by
  have h₁ := H.packing.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
  have he : (0 : ℝ) < e := Nat.cast_pos.mpr H.order_pos
  have h₂ := mul_lt_mul_of_pos_left hz he
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg h)
  have hg' : (h : ℝ) * r ≤ e + g := by exact_mod_cast hg
  refine ⟨?_, ?_⟩
  · by_contra! hn
    have hn' : (h : ℝ) * r ≤ e := by exact_mod_cast hn
    nlinarith only [h₂, h₃, mul_le_mul_of_nonneg_right hn' hY.le]
  · nlinarith only [h₂, mul_le_mul_of_nonneg_right hg' hY.le]

/-- The paired fifth slot rules out a surplus in the top fourfold window. -/
theorem g38_top_quarter (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (hlo : 1 / 24 ≤ a) (hhi : a ≤ 7 / 30) : windowMass P a (7 / 30) ≤ a / 4 := by
  by_contra! hz
  obtain ⟨e, r, H⟩ := Row0.exists_pure_window_bounds hP hdiv (by linarith) hhi
    (h := 4) (ray := fun _ => False) (by decide) (by norm_num; linarith)
    (by simpa using hz) (fun _ hf _ => hf.elim)
  have hr := H.rank_pos
  have he := H.rank_even (by decide)
  have hmod := Nat.mod_lt e (by decide : 0 < 2)
  obtain ⟨hs, hD⟩ := surplus_holes H (by linarith) (by norm_num; linarith) (g := 1) (by omega)
  have hroom : e < r + 4 * (r - 1) := by
    by_contra! hn
    have hsmall : e ≤ 11 := by omega
    have hdiv' := H.order_omits
    interval_cases e <;> norm_num at * <;> omega
  have hc := H.paired hroom (by norm_num at hD; linarith)
  norm_num at hc hD
  linarith only [hc, hD, hlo]

/-- Five slots through the first shorter cutoff cost one period. -/
theorem g38_fivefold (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (hlo : 2 / 45 ≤ a) (hhi : a ≤ 7 / 125) :
    windowMass P a (7 / 30 - a) ≤ a / 5 := by
  by_contra! hz
  obtain ⟨e, r, H⟩ := Row0.exists_pure_window_bounds hP hdiv (by linarith)
    (t := 7 / 30 - a) (by linarith) (h := 5) (ray := fun _ => False)
    (by decide) (by norm_num; linarith) (by simpa using hz) (fun _ hf _ => hf.elim)
  have hr := H.rank_pos
  have he := H.rank_le
  obtain ⟨hs, hD⟩ := surplus_holes H (by linarith) (by norm_num; linarith) (g := 3) (by omega)
  by_cases hroom : e < r + 5 * (r - 1)
  · have hc := H.paired hroom (by norm_num at hD; linarith)
    norm_num at hc hD
    linarith only [hc, hD, hlo]
  have hsmall : e ≤ 19 := by omega
  have hcases : (e = 8 ∧ r = 2) ∨ (e = 9 ∧ r = 2) ∨ (e = 19 ∧ r = 4) := by
    have hdiv' := H.order_omits
    interval_cases e <;> norm_num at * <;> omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hc := H.low_six (Or.inl rfl) (by decide) (by norm_num; linarith)
    norm_num at hc
    linarith only [hc, hz, hlo]
  · have hc := H.low_six (Or.inr rfl) (by decide) (by norm_num; linarith)
    norm_num at hc
    linarith only [hc, hz, hlo]
  · have hc := H.forced 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num; linarith)
    norm_num at hc
    linarith only [hc, hz, hlo]

/-- Six copies at period twice the minimum bound the two adjacent middle windows.
The trim restores the excess of the original cutoff over its six-slot budget. -/
theorem g38_two_windows (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (hlo : 2 / 45 ≤ a) (hhi : a ≤ 7 / 125) :
    windowMass P a (7 / 30 - a) + windowMass P a (7 / 30 - 2 * a) ≤
      a / 3 + max 0 (7 / 30 - a - (1 + 2 * a) / 6) := by
  let t := min (7 / 30 - a) ((1 + 2 * a) / 6)
  have ht : 2 * a ≤ t := le_min (by linarith) (by linarith)
  have hbud : 6 * t ≤ 1 + 2 * a := by linarith only [min_le_right (7 / 30 - a) ((1 + 2 * a) / 6)]
  have hy := Row25.high_groupPeriod hP (by linarith) (p := 2) (by decide)
  norm_num at hy
  have hz₀ : windowMass P (2 * a) t ≤ 2 * a / 6 := by
    by_contra! hz
    obtain ⟨e, r, H⟩ := Row0.exists_pure_window_bounds_of_period hP hdiv (by linarith) hy
      (by linarith) ht (h := 6) (ray := fun _ => False) (by decide)
      (by simpa using hbud) (by simpa using hz) (fun _ hf _ => hf.elim)
    have hr := H.rank_pos
    have he := H.rank_even (by decide)
    have hmod := Nat.mod_lt e (by decide : 0 < 2)
    obtain ⟨hs, hD⟩ := surplus_holes H (by linarith) (by norm_num; linarith) (g := 3) (by omega)
    by_cases hroom : e < r + 6 * (r - 1)
    · have hc := H.paired hroom (by norm_num at hD; linarith)
      norm_num at hc hD
      linarith only [hc, hD, hbud, hlo]
    rcases sixfold_extra_ranks H.order_omits hr he hs hroom with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := H.rank_nine rfl (by decide)
      omega
    all_goals
      have hc := H.forced 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by norm_num; linarith)
      norm_num at hc
      linarith only [hc, hz, hbud, hlo]
  have ht' : t ≤ 7 / 30 - a := min_le_left _ _
  have hlip := (Shared.windowMassBounds U S P _ _ hP.toIsProfile hy).2.1 t _ ht'
  have hsum : windowMass P a (7 / 30 - a) + windowMass P a (7 / 30 - 2 * a) =
      windowMass P (2 * a) (7 / 30 - a) := by
    unfold windowMass
    rw [show 7 / 30 - a - a = 7 / 30 - 2 * a by ring,
      show 7 / 30 - 2 * a - a = 7 / 30 - a - 2 * a by ring]
    ring
  rw [hsum]
  rcases le_total (7 / 30 - a) ((1 + 2 * a) / 6) with h | h
  · rw [show t = 7 / 30 - a from min_eq_left h] at hz₀
    linarith only [hz₀, le_max_left 0 (7 / 30 - a - (1 + 2 * a) / 6)]
  · rw [show t = (1 + 2 * a) / 6 from min_eq_right h] at hlip hz₀
    linarith only [hlip, hz₀, le_max_right 0 (7 / 30 - a - (1 + 2 * a) / 6)]

end Erdos361.Row0Ranges
