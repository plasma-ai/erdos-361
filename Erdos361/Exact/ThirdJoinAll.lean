module

public import Erdos361.Exact.ThirdJoinExact
public import Erdos361.Exact.ThirdJoinProfile
import Erdos361.Exact.ThirdExtend
import Erdos361.Exact.ThirdExtendProfile
import Mathlib.Tactic.NormNum

/-! # The transition below one third and both fixed floor cutoffs -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- At a moving transition each column has its own comparison. -/
theorem third_join_moving {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (19 / 60))) :
    ∀ᶠ n in atTop, 60 ∣ n →
      let N := M n
      let low := N - n / 4 + 2 + triangularInverse (n - 3 * N + 2)
      let high := n / 4 + 1
      intervalMaximumSize N n = (if 7 ∣ n then low else max (sevenCount N n + 3) low) ∧
      intervalMaximumSize (n - N - 1) n =
        (if 7 ∣ n then high else max (n / 2 - N + sevenCount N n + 1) high) :=
  third_join_exact third_join_profile hM

/-- With the two fixed floors the interval attains both maxima,
including at the transition. -/
theorem third_interval_counts {s : ℝ} (hl : 19 / 60 ≤ s) (hu : s ≤ 1 / 3) :
    ∀ᶠ n in atTop, 60 ∣ n →
      maximumSizeReal s n =
        ⌊s * n⌋₊ - n / 4 + 2 + triangularInverse (n - 3 * ⌊s * n⌋₊ + 2) ∧
      maximumSizeReal (1 - s) n = n / 4 + 1 := by
  rcases hl.eq_or_lt with rfl | h
  · filter_upwards [third_join_real third_join_profile] with n he
    intro hd
    have hf : ⌊(19 : ℝ) / 60 * n⌋₊ = 19 * n / 60 := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (19 * n) 60
    rw [hf, show 19 * n / 60 - n / 4 = n / 15 by omega,
      show (1 : ℝ) - 19 / 60 = 41 / 60 by norm_num]
    exact he hd
  exact third_extend_real h hu (third_extend_profile h hu)

theorem square_root_third_interval {s : ℝ} (hl : 19 / 60 ≤ s) (hu : s ≤ 1 / 3) :
    SquareRootBound s (fun n => 60 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 60 ∣ n) := by
  rcases hl.eq_or_lt with rfl | h
  · rw [show (1 : ℝ) - 19 / 60 = 41 / 60 by norm_num]
    exact square_root_third_join third_join_profile
  exact square_root_third_extend h hu (third_extend_profile h hu)

end Erdos361.Reciprocal
