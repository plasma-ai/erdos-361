module

public import Erdos361.Exact.OuterProfileData
public import Erdos361.UpperBound.Outer.Bands.TopReservePhysical

/-! # Single-label lengths for sparse supports in the outer bands -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- At order 32 the target is a nonzero multiple of eight. -/
def outerSparseSteps (d : ℕ) : ℕ := if d = 32 then 24 else d - 1

/-- Combine the single-label and two-label word lengths. -/
noncomputable def outerSparseRate (j d : ℕ) : ℝ :=
  1 / (outerSparseSteps d : ℝ) + ((j : ℝ) - 2) / ((d / 2 : ℕ) : ℝ)

end Erdos361.Reciprocal
