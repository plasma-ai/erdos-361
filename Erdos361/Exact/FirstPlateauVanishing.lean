module

import all Erdos361.UpperBound.Rows.Row1.Vanishing

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row20.Main
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Rows.Row19.Small
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A strict comparison at vanishing scales -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row1.FirstPlateau

open Shared

private theorem lt_of_ramp_windows {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y v : ℝ} {y : ℕ → ℕ} {k : ℕ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 50) (hy : IsActualPeriod U S y Y)
    (ht₀ : 2 / 9 ≤ 79 / 280 - k * Y) (ht₁ : 79 / 280 - k * Y ≤ 19 / 80)
    (hv₀ : 83 / 280 ≤ v) (hv₁ : v ≤ 3 / 10) (hv : 79 / 280 + Y ≤ v)
    (hscore : Row19.ramp (79 / 280 - k * Y) + k * (Row20.ramp v - 1 / 20) < 1 / 20) :
    P (79 / 280) < 1 / 20 := by
  by_contra! hex
  have hLo := (Row19.scaled_small ht₀ ht₁).profile_le hP hS ha ha'
  have hright := Row20.scaled_all (s := v) (by simpa only [Row20.left] using hv₀)
    (by simpa only [Row20.right] using hv₁)
  have hHi := hright.profile_le hP hS ha (by linarith)
  have htail : windowMass P Y (79 / 280 + Y) ≤ Row20.ramp v - 1 / 20 := by
    unfold windowMass
    rw [add_sub_cancel_right]
    linarith [profile_monotone hP.toIsProfile hv]
  have hprefix := precede_windows (s := 79 / 280) hP hy k
  linarith only [hLo, hprefix, mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg k), hscore, hex]

private theorem lt_of_three_windows {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 50) (hy : IsActualPeriod U S y Y)
    (hYlo : 5 / 336 ≤ Y) (hYhi : Y ≤ 1 / 56) : P (79 / 280) < 1 / 20 := by
  refine lt_of_ramp_windows (k := 3) (v := 79 / 280 + Y) hP hS ha ha' hy
    (by norm_num; linarith) (by norm_num; linarith) (by linarith) (by linarith) le_rfl ?_
  norm_num [Row19.ramp, Row20.ramp]
  linarith

theorem vanishing {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 280) : P (79 / 280) < 1 / 20 := by
  obtain ⟨y, Y, hy, hl, hu⟩ : ∃ y Y, IsActualPeriod U S y Y ∧ 5 / 336 ≤ Y ∧ Y ≤ 1 / 56 := by
    rcases le_or_gt a (1 / 336) with h | h
    · obtain ⟨y, Y, hy, hl, hu⟩ := exists_period_below_one_fiftySixth hP (hS.mono fun _ h => h.2) h
      exact ⟨y, Y, hy, by linarith, hu⟩
    refine ⟨fun n => 5 * leastPositive (S n), 5 * a, ⟨?_, ?_, by linarith⟩, by linarith, by linarith⟩
    · exact Eventually.of_forall fun n => (S n).nsmul_mem (leastPositive_mem (S n)) 5
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hP.scale.const_mul (5 : ℝ)
  exact lt_of_three_windows hP hS ha (by linarith) hy (by linarith) hu

end Erdos361.Row1.FirstPlateau
