module

public import Erdos361.Exact.OuterTableRows

/-! # Leading slopes of the rows on an open outer band -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Both columns have this coefficient after removing the
complementary pairs from the upper column. -/
noncomputable def OuterRow.slope (k : ℕ) (s : ℝ) : OuterRow → ℝ
  | .active => s - 1 / ((k : ℝ) + 1)
  | .plateau => bandBaseline k
  | .power q => s / q
  | .prime p => (2 * s - 1 / ((p : ℝ) - 1)) / p

end Erdos361.Reciprocal
