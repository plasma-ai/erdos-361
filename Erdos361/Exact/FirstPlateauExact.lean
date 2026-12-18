module

public import Erdos361.Exact.FirstPlateauCounts
import Erdos361.Exact.FirstPlateauSmall

/-! # The exact counts from one quarter to the first transition -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {s : ℝ}

/-- Both counts hold for any integer cutoffs with the given limiting ratio. -/
theorem first_plateau_exact (hl : 1 / 4 < s) (hu : s < 79 / 280) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n →
      intervalMaximumSize (M n) n = n / 20 + 4 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + n / 20 + 1 :=
  first_plateau_exact_of_exclusion hl hu first_plateau_small hM

/-- The short cutoff uses the floor. The reflection uses the last
integer strictly below the short real cutoff. -/
theorem first_plateau_real (hl : 1 / 4 < s) (hu : s < 79 / 280) :
    ∀ᶠ n in atTop, 420 ∣ n →
      maximumSizeReal s n = n / 20 + 4 ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + n / 20 + 1 :=
  first_plateau_real_of_exclusion hl hu first_plateau_small

theorem square_root_first_plateau (hl : 1 / 4 < s) (hu : s < 79 / 280) :
    SquareRootBound s (fun n => 420 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 420 ∣ n) :=
  square_root_first_plateau_of_exclusion hl hu first_plateau_small

end Erdos361.Reciprocal
