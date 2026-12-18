module

public import Erdos361.Exact.OrderFiveTable
public import Erdos361.Exact.SevenEndpointLeft
import Erdos361.Exact.HalfMiddleExact
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The central interval for every target

For multiples of thirty, the order-seven count applies on the left
of eleven twenty-fourths unless the target is divisible by seven.
For every other target the order-five table already applies.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Both floor cutoffs, indexed by the smaller real cutoff. -/
noncomputable def centralCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if ¬ 30 ∣ n then orderFiveCounts s n
  else if s < 11 / 24 ∧ ¬ 7 ∣ n then
    (sevenMoreCount M n + 2, n / 2 - N + sevenMoreCount N n + 1)
  else (M - n / 3 + 1 + triangularInverse (n - 2 * M), n / 6 + 1)

/-- The whole closed band from eleven twenty-fourths to thirteen
twenty-fourths has one table for all targets. -/
theorem central_closed {s : ℝ} (hl : 11 / 24 ≤ s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = centralCounts s n := by
  have h : ∀ᶠ n : ℕ in atTop, 30 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) =
        (⌊s * n⌋₊ - n / 3 + 1 + triangularInverse (n - 2 * ⌊s * n⌋₊), n / 6 + 1) := by
    rcases hl.eq_or_lt with rfl | h
    · filter_upwards [seven_endpoint_real] with n he
      intro h30
      have hf : ⌊(11 : ℝ) / 24 * n⌋₊ = 11 * n / 24 := by
        rw [div_mul_eq_mul_div]
        simpa using Nat.floor_div_eq_div (K := ℝ) (11 * n) 24
      rw [show (1 : ℝ) - 11 / 24 = 13 / 24 by norm_num, hf, (he h30).1, (he h30).2]
    filter_upwards [maximumSizeReal_half_middle_thirty h (by linarith),
      maximumSizeReal_half_middle_thirty (c := 1 - s) (by linarith) (by linarith)]
      with n hlo hhi
    intro h30
    have h6 : 6 ∣ n := by omega
    rw [hlo h30, hhi h30, ← half_value_pair (by linarith : 0 < s) hu h6]
    simp only [halfValue, h6, ite_true]
  filter_upwards [h, order_five_upper (by linarith : 7 / 16 < s) hu] with n h30 h5
  by_cases hd : 30 ∣ n
  · simp only [centralCounts, hd, hl.not_gt, not_true_eq_false, false_and, ite_false, h30 hd]
  · simp only [centralCounts, ite_eq_left hd, h5 hd]

/-- The same table works on an open neighborhood of the closed band.
The width is independent of the cutoff. The threshold may depend on it. -/
theorem central_exact :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 11 / 24 - δ < s → s ≤ 1 / 2 →
      ∀ᶠ n : ℕ in atTop,
        (maximumSizeReal s n, maximumSizeReal (1 - s) n) = centralCounts s n := by
  obtain ⟨δ, hd, hw⟩ := seven_endpoint_left
  refine ⟨min δ (1 / 48), lt_min hd (by norm_num), ?_⟩
  intro s hl hu
  rcases le_or_gt (11 / 24) s with h | h
  · exact central_closed h hu
  have h₁ : 7 / 16 < s := by linarith [min_le_right δ (1 / 48)]
  have h₂ : 11 / 24 - δ < s := by linarith [min_le_left δ (1 / 48)]
  filter_upwards [hw s h₂ h, order_five_upper h₁ hu] with n h30 h5
  by_cases hd : 30 ∣ n
  · rw [(h30 hd).1, (h30 hd).2]
    by_cases h7 : 7 ∣ n <;> simp [centralCounts, hd, h, h7]
  · simp only [centralCounts, ite_eq_left hd, h5 hd]

end Erdos361.Reciprocal
