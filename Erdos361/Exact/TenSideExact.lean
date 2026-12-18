module

public import Erdos361.Exact.TenSideExactMoving
import Erdos361.Exact.TenSideProfile

/-! # Both order-ten transitions for multiples of 4620 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- If thirteen does not divide the target, the order-thirteen ramp
meets the band count at 133/440. -/
theorem ten_side_free_exact {s : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36)
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 4620 ∣ n ∧ ¬ 13 ∣ n →
      intervalMaximumSize (M n) n =
        tenSideChoose s (133 / 440) (3 * n / 55 + 5) (finalRampCount 13 3 (M n) n + 4) ∧
      intervalMaximumSize (n - M n - 1) n =
        tenSideChoose s (133 / 440) (n / 2 - M n + 3 * n / 55 + 1)
          (finalRampCount 13 8 (n - M n - 1) n + 5) :=
  ten_side_free_of_profile hl hu (ten_side_free hl hu) hM

/-- On multiples of 60060 the terminal interval meets the band
count at 67/220. -/
theorem ten_side_div_exact {s : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36)
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60060 ∣ n →
      intervalMaximumSize (M n) n =
        tenSideChoose s (67 / 220) (3 * n / 55 + 5)
          (M n - n / 4 + 2 + triangularInverse (n - 3 * M n + 2)) ∧
      intervalMaximumSize (n - M n - 1) n =
        tenSideChoose s (67 / 220) (n / 2 - M n + 3 * n / 55 + 1) (n / 4 + 1) :=
  ten_side_div_of_profile hl hu (ten_side_div hl hu) hM

end Erdos361.Reciprocal
