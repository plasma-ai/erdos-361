module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FourSmallTail
import Erdos361.UpperBound.Rows.Row18.Main
import Erdos361.UpperBound.Rows.T3.PairRows
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # A gap in the possible periods below the quarter scale -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

private theorem quarter_bridge_period_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s u v Y : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n)
    (ha : 0 < a) (has : a ≤ s) (hhi : s < 4 / 9) (hmass : P s = s / 4)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (huv : u ≤ v)
    (hbud : 2 * (u + v) ≤ 1 + Y) (htail : u + v - 3 * Y / 2 ≤ s) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  classical
  by_contra! hgt
  obtain ⟨e, heZ, b, C, θ, μ, hodd, -, hmiss, -, -, -, hcard, -, hθ, htailC, -⟩ :=
    T3.pairExcess_rows (c₀ := s) hP h210 (by norm_num) hy hu huv hbud htail
      (by linarith) (by linarith) (by linarith) (by linarith) has hgt
  have he : 7 ≤ e := by
    obtain ⟨k, hk⟩ := hodd
    by_contra! hlt
    rcases show e = 1 ∨ e = 3 ∨ e = 5 by omega with rfl | rfl | rfl <;> exact hmiss (by decide)
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  let F (n : ℕ) := s * n + θ n
  have hF : Tendsto (fun n => F n / n) U (𝓝 s) := by
    simpa only [F, add_div, mul_div_assoc, mul_one, add_zero] using (hone.const_mul s).add hθ
  let z := (3 * s + 4 / 9) / 4
  have hz : s < z := by dsimp [z]; linarith
  have hzt : z ≤ 4 / 9 := by dsimp [z]; linarith
  have hbound := four_small_tail hP (by omega : 3 * e ≤ 7 * C.card)
    (by linarith : 0 ≤ z) hz hzt hF htailC
  have hcap := Row18.profile_le_right hP h210 (by norm_num : (5 : ℝ) / 12 ≤ 4 / 9) le_rfl ha
  have hzmono := profile_monotone hP.toIsProfile hz.le
  dsimp [z] at hbound
  linarith

theorem quarter_bridge_period_gap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n)
    (hl : 13 / 30 ≤ s) (hhi : s < 4 / 9) (hmass : P s = s / 4)
    (ha : (2 - 3 * s) / 7 ≤ a) (has : a < s / 4) :
    P (s / 4) ≤ P (s - 1 / 3) := by
  by_contra! h
  let ε := (P (s / 4) - P (s - 1 / 3)) / 4
  have he : 0 < ε := by unfold ε; linarith
  have hw := profile_sub_le hP.toIsProfile (show s - 1 / 3 ≤ s / 4 by linarith)
  have hband : P (s - 1 / 3 + ε) < P (s / 4 - ε) := by
    have := profile_sub_le hP.toIsProfile (show s - 1 / 3 ≤ s - 1 / 3 + ε by linarith)
    have := profile_sub_le hP.toIsProfile (show s / 4 - ε ≤ s / 4 by linarith)
    unfold ε at *
    linarith
  obtain ⟨y, Y, hY, hY', hmem, hlim⟩ := T3.exists_member_of_lt hP
    (show 0 ≤ s - 1 / 3 + ε by linarith) (by unfold ε; linarith) hband
  have hy : IsActualPeriod U S y Y := ⟨hmem, hlim, by linarith⟩
  -- Trim the cutoff enough to meet the pair budget while keeping more than Y sites.
  let c := (3 * s / 4 + Y + min s ((1 + 7 * Y) / 4)) / 2
  have hc : 3 * s / 4 + Y < min s ((1 + 7 * Y) / 4) := lt_min (by linarith) (by linarith)
  have hc1 : 3 * s / 4 + Y < c := by unfold c; linarith
  have hc2 : c < min s ((1 + 7 * Y) / 4) := by unfold c; linarith
  obtain ⟨hcs, hcb⟩ := lt_min_iff.mp hc2
  have pair {u v : ℝ} := quarter_bridge_period_pair (u := u) (v := v) hP h210 (by linarith) (by linarith) hhi hmass hy
  have hp₁ := pair (u := c - 3 * Y) (v := c)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hp₂ := pair (u := c - 2 * Y) (v := c - Y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
    (c - 3 * Y - Y) (by linarith)
  simp only [windowMass, show c - 2 * Y - Y = c - 3 * Y by ring,
    show c - Y - Y = c - 2 * Y by ring] at hp₁ hp₂
  linarith [profile_sub_le hP.toIsProfile hcs.le]

end Erdos361.Reciprocal
