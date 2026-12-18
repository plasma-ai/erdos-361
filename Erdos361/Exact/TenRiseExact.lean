module

public import Erdos361.Exact.TenRiseExactCounts
import Erdos361.Exact.TenRiseProfile

/-! # The rising order-ten formula on multiples of 4620 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {s : ℝ}

private theorem ten_rise_control (hl : 921 / 3080 < s) (hu : s < 3 / 10) :
    TenRiseControl s :=
  fun hP hS hm => ten_rise_profile hP hS hl hu hm

/-- Both counts hold for any integer cutoffs with the given limiting ratio. -/
theorem ten_rise_exact (hl : 921 / 3080 < s) (hu : s < 3 / 10) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 4620 ∣ n →
      intervalMaximumSize (M n) n = M n - 27 * n / 110 + 7 ∧
      intervalMaximumSize (n - M n - 1) n = 14 * n / 55 + 1 :=
  ten_rise_exact_of_profile hl hu (ten_rise_control hl hu) hM

/-- The literal floors for the lower and reflected cutoffs. -/
theorem ten_rise_real (hl : 921 / 3080 < s) (hu : s < 3 / 10) :
    ∀ᶠ n in atTop, 4620 ∣ n →
      maximumSizeReal s n = ⌊s * n⌋₊ - 27 * n / 110 + 7 ∧
      maximumSizeReal (1 - s) n = 14 * n / 55 + 1 :=
  ten_rise_real_of_profile hl hu (ten_rise_control hl hu)

theorem square_root_ten_rise (hl : 921 / 3080 < s) (hu : s < 3 / 10) :
    SquareRootBound s (fun n => 4620 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 4620 ∣ n) :=
  square_root_ten_rise_of_profile hl hu (ten_rise_control hl hu)

end Erdos361.Reciprocal
