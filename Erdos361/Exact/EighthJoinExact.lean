module

public import Erdos361.Exact.EighthJoinExactOfProfile
import Erdos361.Exact.EighthJoinProfile

/-! # The exact switch at 23/60 for multiples of 4620 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

theorem eighth_join_moving {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (23 / 60))) :
    ∀ᶠ n in atTop, 4620 ∣ n →
      intervalMaximumSize (M n) n = max (n / 12 + 3) (M n - 3 * n / 10 + 5) ∧
      intervalMaximumSize (n - M n - 1) n = max (n / 2 - M n + n / 12 + 2) (n / 5 + 1) :=
  eighth_join_moving_of_profile eighth_join_profile hM

theorem eighth_join_real :
    ∀ᶠ n : ℕ in atTop, 4620 ∣ n →
      maximumSizeReal (23 / 60) n = n / 12 + 5 ∧
      maximumSizeReal (37 / 60) n = n / 5 + 3 :=
  eighth_join_real_of_profile eighth_join_profile

theorem square_root_eighth_join :
    SquareRootBound (23 / 60) (fun n => 4620 ∣ n) ∧
    SquareRootBound (37 / 60) (fun n => 4620 ∣ n) :=
  square_root_eighth_join_of_profile eighth_join_profile

end Erdos361.Reciprocal
