module

public import Erdos361.Exact.EighthRampRightOfProfile
import Erdos361.Exact.EighthRamp

/-! # Both counts at the right endpoint of the order-eleven ramp -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- At a moving cutoff the order-five and order-eleven counts must
be compared separately in each column. -/
theorem eighth_ramp_right_moving {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (27 / 70))) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      intervalMaximumSize (M n) n =
        max (M n - 3 * n / 10 + 5) (finalRampCount 11 3 (M n) n + 3) ∧
      intervalMaximumSize (n - M n - 1) n =
        max (n / 5 + 1) (finalRampCount 11 6 (n - M n - 1) n + 4) :=
  eighth_ramp_right_moving_of_profile (fun D => (eighth_ramp_alternative D).2) hM

/-- The inclusive reflected endpoint uses the prefix ending one site earlier. -/
theorem eighth_ramp_right_mirror {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (27 / 70))) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      intervalMaximumSize (n - M n) n =
        max (n / 5 + 1) (finalRampCount 11 6 (n - M n) n + 4) :=
  eighth_ramp_right_mirror_of_profile (fun D => (eighth_ramp_alternative D).2) hM

/-- At the fixed floors the order-five count wins below and ties above. -/
theorem eighth_ramp_right_counts :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      maximumSizeReal (27 / 70) n = 3 * n / 35 + 5 ∧
      maximumSizeReal (1 - 27 / 70) n = n / 5 + 1 :=
  eighth_ramp_right_counts_of_profile (fun D => (eighth_ramp_alternative D).2)

/-- Both fixed ratios have a single linear term with a constant remainder. -/
theorem square_root_eighth_ramp_right :
    SquareRootBound (27 / 70) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) ∧
      SquareRootBound (1 - 27 / 70) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) :=
  square_root_eighth_ramp_right_of_profile (fun D => (eighth_ramp_alternative D).2)

end Erdos361.Reciprocal
