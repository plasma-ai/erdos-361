module

public import Erdos361.Exact.RampFiveMore
import Erdos361.Exact.BandCountUniform
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An order-five interval about three eighths

Subtract a third of the target. On multiples of six the shift is
integral and sends three eighths to one twenty-fourth.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The lower count and its reflected count hold with one width and
threshold, including integer endpoints above three eighths. -/
theorem ramp_five_window :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (3 / 8 - δ) * n ≤ (N : ℝ) →
      (N : ℝ) ≤ (3 / 8 + δ) * n → 6 ∣ n → ¬ 5 ∣ n →
        intervalMaximumSize N n = rampFiveMoreCount N n + 1 ∧
        intervalMaximumSize (n - N - 1) n = n / 2 - N + rampFiveMoreCount N n := by
  let P (n N : ℕ) := 6 ∣ n → ¬ 5 ∣ n →
    intervalMaximumSize N n = rampFiveMoreCount N n + 1 ∧
    intervalMaximumSize (n - N - 1) n = n / 2 - N + rampFiveMoreCount N n
  have hshift : Tendsto (fun n : ℕ => ((n / 3 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 3)) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    have h := Shared.abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 3) n
    have he : ⌊(1 / 3 : ℝ) * n⌋₊ = n / 3 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 3
    rwa [he] at h
  obtain ⟨δ, hδ, hwin⟩ := band_uniform_both (k := 24)
      (P := fun n m => P n (m + n / 3)) (by decide) (by
    intro M hM
    apply ramp_five_more_exact (M := fun n => M n + n / 3) (by norm_num) le_rfl
    have h := hM.add hshift
    norm_num at h
    simpa only [Nat.cast_add, add_div] using h)
  refine ⟨min δ (1 / 24), lt_min hδ (by norm_num), ?_⟩
  filter_upwards [hwin] with n h
  intro N hl hu h6 h5
  have he : 3 * ((n / 3 : ℕ) : ℝ) = n := by
    exact_mod_cast (show 3 * (n / 3) = n by omega)
  have hsmall := mul_le_mul_of_nonneg_right
    (min_le_right δ (1 / 24)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hlarge := mul_le_mul_of_nonneg_right
    (min_le_left δ (1 / 24)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hN : n / 3 ≤ N := by
    exact_mod_cast (show ((n / 3 : ℕ) : ℝ) ≤ N by linarith)
  have hp := h (N - n / 3)
    (by rw [Nat.cast_sub hN]; norm_num; linarith)
    (by rw [Nat.cast_sub hN]; norm_num; linarith)
  rw [Nat.sub_add_cancel hN] at hp
  exact hp h6 h5

/-- The real order-five formulas extend strictly past three eighths
and, by reflection, strictly below five eighths. -/
theorem ramp_five_beyond :
    ∃ b : ℝ, 3 / 8 < b ∧ b < 17 / 36 ∧ ∀ s : ℝ, 1 / 3 < s → s ≤ b →
      ∀ᶠ n in atTop, ¬ 30 ∣ n →
        maximumSizeReal s n = rampFiveMoreValue s n ∧
        maximumSizeReal (1 - s) n = rampFiveMoreValue (1 - s) n := by
  obtain ⟨δ, hδ, hwin⟩ := ramp_five_window
  refine ⟨min (3 / 8 + δ / 2) (2 / 5), lt_min (by linarith) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro s hl hu
  rcases le_or_gt s (3 / 8) with h | h
  · exact ramp_five_more_real hl h
  obtain ⟨hu, hs⟩ := le_min_iff.mp hu
  apply ramp_five_more_real_of_exact (by linarith) (by linarith)
  intro M hM
  filter_upwards [hwin, hM.eventually (lt_mem_nhds (by linarith : 3 / 8 - δ < s)),
    hM.eventually (gt_mem_nhds (by linarith : s < 3 / 8 + δ)), eventually_gt_atTop 0]
    with n hw hlo hhi hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact hw (M n) ((lt_div_iff₀ hn').mp hlo).le ((div_lt_iff₀ hn').mp hhi).le

end Erdos361.Reciprocal
