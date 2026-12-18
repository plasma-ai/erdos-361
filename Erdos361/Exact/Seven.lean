module

public import Erdos361.Exact.SevenWindow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # The exact order-seven counts at three tenths and seven tenths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The high cutoff is integral on multiples of sixty, so its reflected
prefix ends one site before the lower cutoff. -/
theorem seven_tenths :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n →
      maximumSizeReal (3 / 10) n = sevenCount (3 * n / 10) n + 3 ∧
      maximumSizeReal (7 / 10) n = n / 5 + sevenCount (3 * n / 10 - 1) n + 2 := by
  obtain ⟨δ, hδ, hwin⟩ := seven_window
  have hone := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [hwin, hone.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0]
    with n hw hδn hn
  intro h60 h7
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn'] at hδn
  have he : 10 * ((3 * n / 10 : ℕ) : ℝ) = 3 * n := by
    exact_mod_cast (show 10 * (3 * n / 10) = 3 * n by omega)
  have he' : 10 * ((7 * n / 10 : ℕ) : ℝ) = 7 * n := by
    exact_mod_cast (show 10 * (7 * n / 10) = 7 * n by omega)
  have hlow : ⌊(3 : ℝ) / 10 * n⌋₊ = 3 * n / 10 := by
    rw [show (3 : ℝ) / 10 * n = ((3 * n / 10 : ℕ) : ℝ) by linarith, Nat.floor_natCast]
  have hhigh : ⌊(7 : ℝ) / 10 * n⌋₊ = 7 * n / 10 := by
    rw [show (7 : ℝ) / 10 * n = ((7 * n / 10 : ℕ) : ℝ) by linarith, Nat.floor_natCast]
  have hsub : ((3 * n / 10 - 1 : ℕ) : ℝ) = ((3 * n / 10 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hl := (hw (3 * n / 10) (by linarith) (by linarith) h60 h7).1
  have hu := (hw (3 * n / 10 - 1) (by linarith) (by linarith) h60 h7).2
  change intervalMaximumSize ⌊(3 : ℝ) / 10 * n⌋₊ n = _ ∧
    intervalMaximumSize ⌊(7 : ℝ) / 10 * n⌋₊ n = _
  rw [hlow, hhigh]
  rw [show n - (3 * n / 10 - 1) - 1 = 7 * n / 10 by omega] at hu
  exact ⟨hl, by omega⟩

end Erdos361.Reciprocal
