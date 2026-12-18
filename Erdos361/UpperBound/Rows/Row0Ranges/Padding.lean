module

public import Erdos361.UpperBound.Rows.Row0Ranges.Assembly
import Erdos361.Certificates.SmallScale.Cover
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0Ranges.SmallRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 0 for minima up to `1/250`

Pad the least
positive member `x` to the multiple `Y = x ⌈n / (500 x)⌉`, an actual period whose scale `y`
lies in `[1/500, 1/250]`. The certificate covers that range by closed cells `[l, r]`
(`smallScale_cover`). The prefix through `7/30` splits into `⌈S/l⌉` windows of width `y`, whose
masses satisfy the rows of the cell (`smallScale_rowsHold`), so their total `P(7/30)` is at most
`1/30`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0Ranges

open Certificates.SmallScale Shared

/-- **Row 0 on `[0, 1/250]`**. On multiples of `60060`, a submonoid
omitting `n` whose least positive member has scale at most `1/250` has at most
`(1/30 + o(1)) n` positive members through `7n/30`. -/
theorem padding_scaled : Range 0 (1 / 250) := by
  classical
  refine scaledPrefixBound_of_profiles fun U S P a hP hS ha _ haHi hexcess => ?_
  have hU := hP.le_atTop
  set x : ℕ → ℕ := fun n => leastPositive (S n) with hx
  -- The padded period `Y = x ⌈n / (500 x)⌉`.
  set Y : ℕ → ℕ := fun n => if n ≤ 500 * x n then x n else (n / (500 * x n) + 1) * x n
    with hYdef
  have hYmem : ∀ᶠ n in U, Y n ∈ S n := by
    filter_upwards [hS] with n ⟨_, hx0⟩
    have hxS : x n ∈ S n := leastPositive_mem_of_pos hx0
    simp only [hYdef]
    split_ifs
    · exact hxS
    · simpa only [smul_eq_mul] using (S n).nsmul_mem hxS (n / (500 * x n) + 1)
  -- Its scale lies in `[1/500, max(x/n, 1/250)]`.
  have hYbounds : ∀ᶠ n in U, 1 / 500 ≤ (Y n : ℝ) / n ∧
      (Y n : ℝ) / n ≤ max ((x n : ℝ) / n) (1 / 250) := by
    filter_upwards [hS, hU (eventually_gt_atTop 0)] with n ⟨_, hx0⟩ hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    simp only [hYdef]
    split_ifs with hnx
    · have : (n : ℝ) ≤ 500 * x n := by exact_mod_cast hnx
      refine ⟨?_, le_max_left _ _⟩
      rw [le_div_iff₀ hn']
      linarith
    · set q := n / (500 * x n) with hq
      have hlo : n < 500 * x n * (q + 1) := by
        have := Nat.lt_mul_div_succ n (Nat.mul_pos (by norm_num : 0 < 500) hx0)
        rwa [← hq] at this
      have hhi : 500 * x n * q ≤ n := by
        have := Nat.mul_div_le n (500 * x n)
        rwa [← hq] at this
      have hlo' : (n : ℝ) < 500 * ((q + 1) * x n : ℕ) := by
        push_cast
        have : ((n : ℕ) : ℝ) < ((500 * x n * (q + 1) : ℕ) : ℝ) := by exact_mod_cast hlo
        push_cast at this
        linarith
      have hhi' : (500 : ℝ) * x n * q ≤ n := by exact_mod_cast hhi
      have hxn : (500 : ℝ) * x n < n := by exact_mod_cast (by omega : 500 * x n < n)
      refine ⟨?_, le_trans ?_ (le_max_right _ _)⟩
      · rw [le_div_iff₀ hn']
        linarith
      · rw [div_le_iff₀ hn']
        push_cast
        linarith
  have hscale : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hxle : ∀ᶠ n in U, (x n : ℝ) / n ≤ 1 / 250 + 1 :=
    (hscale.eventually (gt_mem_nhds (by linarith : a < 1 / 250 + 1))).mono fun _ h => h.le
  obtain ⟨y, hy₁, -, hYlim⟩ := boundedTendsto U (fun n => (Y n : ℝ) / n) (1 / 500) (1 / 250 + 1)
    (by
      filter_upwards [hYbounds, hxle] with n hn hxn
      exact ⟨hn.1, hn.2.trans (max_le hxn (by norm_num))⟩)
  have hy₂ : y ≤ 1 / 250 := by
    have := le_of_tendsto_of_tendsto hYlim (hscale.max tendsto_const_nhds)
      (hYbounds.mono fun _ h => h.2)
    rwa [max_eq_right haHi] at this
  have hY : IsActualPeriod U S Y y := ⟨hYmem, hYlim, by linarith⟩
  -- The cell of the certificate and its rows.
  obtain ⟨l, r, hl, -, hly, hyr, hbins, hcell⟩ := smallScale_cover hy₁ hy₂
  have hrows := smallScale_rowsHold hP ha (hS.mono fun _ h => h.1) hexcess hY hl hly hyr hbins
  obtain ⟨-, -, hbnd⟩ := windowMassBounds (U : Filter ℕ) S P Y y hP.toIsProfile hY
  have hsum := hcell _ (fun i => (hbnd _).1) hrows
  -- The windows of the cell fill the prefix through `7/30`.
  have hN : (7 / 30 : ℝ) ≤ (binCount l : ℝ) * y := by
    have h₁ : anchor / l ≤ (binCount l : ℚ) := Nat.le_ceil _
    rw [div_le_iff₀ hl] at h₁
    have h₂ : (7 / 30 : ℝ) ≤ (binCount l : ℝ) * l := by
      have := (Rat.cast_le (K := ℝ)).mpr h₁
      push_cast [anchor] at this
      exact this
    nlinarith [mul_le_mul_of_nonneg_left hly (Nat.cast_nonneg (α := ℝ) (binCount l))]
  beta_reduce at hsum
  rw [sum_windowMass_range, profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    (7 / 30 - (binCount l : ℝ) * y) (by linarith), sub_zero] at hsum
  simp only [benchmark] at hsum
  push_cast at hsum
  linarith

end Erdos361.Row0Ranges
