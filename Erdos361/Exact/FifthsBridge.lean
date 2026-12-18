module

public import Erdos361.Exact.FifthsBridgeLinear
public import Erdos361.Exact.FifthsBridgeProfile

/-! # Exact counts between two fifths and three sevenths on multiples of 420 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At the reflected cutoff the strict prefix ends one site below the complementary ceiling. -/
theorem fifths_bridge {s : ℝ} (hl : 2 / 5 < s) (hu : s < 3 / 7) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      maximumSizeReal s n = fifthsBridgeLow ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = fifthsBridgeHigh (n - ⌊(1 - s) * n⌋₊ - 1) n :=
  fifths_bridge_counts hl hu (fifths_bridge_control hl hu)

theorem square_root_fifths_bridge {s : ℝ} (hl : 2 / 5 < s) (hu : s < 3 / 7) :
    SquareRootBound s (fun n => 420 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 420 ∣ n) :=
  square_root_fifths_bridge_of_control hl hu (fifths_bridge_control hl hu)

end Erdos361.Reciprocal
