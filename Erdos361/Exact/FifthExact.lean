module

public import Erdos361.Exact.FifthStableCore
import Erdos361.Exact.FifthProfile

/-! # The exact fifth band on multiples of 420 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem fifth_control {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      FifthLowControl ⌊s * n⌋₊ n ∧ FifthHighControl (n - ⌊(1 - s) * n⌋₊ - 1) n :=
  fifth_control_of_classification hl hu fun D => fifth_profile D

/-- Both maxima, including the two integer cutoffs at the join. -/
theorem fifth_exact {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      maximumSizeReal s n = fifthLow ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = fifthHigh (n - ⌊(1 - s) * n⌋₊ - 1) n :=
  fifth_real_of_control hl hu (fifth_control hl hu)

end Erdos361.Reciprocal
