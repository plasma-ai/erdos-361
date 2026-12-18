module

public import Erdos361.Exact.FourthTableReal
public import Erdos361.Exact.FourthTableBound
import Erdos361.Exact.FourthProfile

/-! # The fourth-band formulas for all multiples of 420 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem fourth_table_real {s : ℝ} (hl : 1 / 5 < s) (hu : s < 1 / 4)
    (p : ℕ) (l b : ℝ) :
    ∀ᶠ n in atTop, FourthClass p l b n →
      maximumSizeReal s n = fourthTableLow p s l b ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = fourthTableHigh p s l b (n - ⌊(1 - s) * n⌋₊ - 1) n :=
  fourth_table_real_of_profile hl hu (fourth_profile hl hu) p l b

theorem square_root_fourth_table {s : ℝ} (hl : 1 / 5 < s) (hu : s < 1 / 4)
    (p : ℕ) (l b : ℝ) :
    SquareRootBound s (FourthClass p l b) ∧ SquareRootBound (1 - s) (FourthClass p l b) :=
  square_root_fourth_of_real hl hu (fourth_table_real hl hu p l b)

end Erdos361.Reciprocal
