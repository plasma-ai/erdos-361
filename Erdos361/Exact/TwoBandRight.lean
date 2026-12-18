module

public import Erdos361.Exact.TwoBandRightFloors
public import Erdos361.Exact.TwoBandRightMoving
import Erdos361.Exact.TwoBandProfile

/-! # Exact counts above two sevenths through the two-band endpoints -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- At each endpoint the two constructions compete for arbitrary moving cutoffs. -/
theorem two_band_right_exact {s B : ℝ} (hl : 2 / 7 < s) (hu : s ≤ B)
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, TwoBandRightClass B n →
      intervalMaximumSize (M n) n = twoBandRightLow s (M n) n ∧
      intervalMaximumSize (n - M n - 1) n = twoBandRightHigh s (n - M n - 1) n :=
  two_band_right_of_profile hl hu (two_band_profile hl hu) hM

/-- Order ten wins the short column at 921/3080. Both reflected
endpoints use the two-band witness. -/
theorem two_band_right_real {s B : ℝ} (hl : 2 / 7 < s) (hu : s ≤ B) :
    ∀ᶠ n in atTop, TwoBandRightClass B n →
      maximumSizeReal s n = (if s = 921 / 3080 then 3 * n / 56 + 7 else (3 * n + 55) / 56 + 4) ∧
      maximumSizeReal (1 - s) n =
        n / 2 - (n - ⌊(1 - s) * n⌋₊ - 1) + (3 * n + 55) / 56 + 1 :=
  two_band_right_real_of_moving hl hu (fun _ => two_band_right_exact hl hu)

theorem square_root_two_band_right {s B : ℝ} (hl : 2 / 7 < s) (hu : s ≤ B) :
    SquareRootBound s (TwoBandRightClass B) ∧
      SquareRootBound (1 - s) (TwoBandRightClass B) :=
  square_root_two_band_right_of_real hl hu (two_band_right_real hl hu)

end Erdos361.Reciprocal
