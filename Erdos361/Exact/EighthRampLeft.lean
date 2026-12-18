module

public import Erdos361.Exact.EighthRampLeftOfProfile
import Erdos361.Exact.EighthRamp

/-! # Both counts at the left endpoint of the order-eleven ramp -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Keep both constructions as the prefix ratio approaches the tie. -/
theorem eighth_ramp_left_moving {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (91 / 240))) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      intervalMaximumSize (M n) n = max (n / 12 + 3) (finalRampCount 11 3 (M n) n + 3) ∧
      intervalMaximumSize (n - M n - 1) n =
        max (n / 2 - M n + n / 12 + 2) (finalRampCount 11 6 (n - M n - 1) n + 4) :=
  eighth_ramp_left_moving_of_profile (fun D => (eighth_ramp_alternative D).2) hM

theorem eighth_ramp_left_counts :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      maximumSizeReal (91 / 240) n = n / 12 + 3 ∧
      let N := n - ⌊(1 - 91 / 240 : ℝ) * n⌋₊ - 1
      maximumSizeReal (1 - 91 / 240) n = n / 2 - N + n / 12 + 2 :=
  eighth_ramp_left_counts_of_profile (fun D => (eighth_ramp_alternative D).2)

theorem square_root_eighth_ramp_left :
    SquareRootBound (91 / 240) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) ∧
      SquareRootBound (1 - 91 / 240) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) :=
  square_root_eighth_ramp_left_of_profile (fun D => (eighth_ramp_alternative D).2)

end Erdos361.Reciprocal
