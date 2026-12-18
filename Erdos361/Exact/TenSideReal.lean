module

public import Erdos361.Exact.TenSideRealFloors
import Erdos361.Exact.TenSideExact

/-! # Both fixed real cutoffs between three tenths and eleven thirty-sixths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem ten_side_real {s : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36) :
    ∀ᶠ n in atTop, 4620 ∣ n →
      maximumSizeReal s n = tenSideRealLow s n ∧
      maximumSizeReal (1 - s) n = tenSideRealHigh s n :=
  ten_side_real_of_moving hl hu (fun _ => ten_side_free_exact hl hu)
    (fun _ => ten_side_div_exact hl hu)

theorem square_root_ten_side {s : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36) :
    SquareRootBound s (fun n => 4620 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 4620 ∣ n) :=
  square_root_ten_side_of_real hl hu (ten_side_real hl hu)

end Erdos361.Reciprocal
