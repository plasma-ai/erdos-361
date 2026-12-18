module

public import Erdos361.Certificates.Row16G15Small.Sample

/-! # Generated small saturated-pair data for the half-pair comparison -/

@[expose] public section

namespace Erdos361.Certificates.Row16G15Small

/-- The twenty-four checked companions over the six possible order-seven targets. -/
def sevenRows : List SevenRow := [
  ⟨1, [2, 3], 2, 4, 3⟩,
  ⟨1, [2, 5], 2, 4, 3⟩,
  ⟨1, [3, 6], 3, 5, 3⟩,
  ⟨1, [5, 6], 6, 6, 4⟩,
  ⟨2, [3, 4], 4, 4, 3⟩,
  ⟨2, [3, 5], 5, 6, 4⟩,
  ⟨2, [4, 6], 4, 4, 3⟩,
  ⟨2, [5, 6], 6, 5, 3⟩,
  ⟨3, [1, 4], 4, 6, 4⟩,
  ⟨3, [1, 6], 6, 4, 3⟩,
  ⟨3, [2, 4], 2, 5, 3⟩,
  ⟨3, [2, 6], 6, 4, 3⟩,
  ⟨4, [1, 5], 1, 4, 3⟩,
  ⟨4, [1, 6], 1, 4, 3⟩,
  ⟨4, [3, 5], 5, 5, 3⟩,
  ⟨4, [3, 6], 3, 6, 4⟩,
  ⟨5, [1, 2], 1, 5, 3⟩,
  ⟨5, [1, 3], 3, 4, 3⟩,
  ⟨5, [2, 4], 2, 6, 4⟩,
  ⟨5, [3, 4], 3, 4, 3⟩,
  ⟨6, [1, 2], 1, 6, 4⟩,
  ⟨6, [1, 4], 4, 5, 3⟩,
  ⟨6, [2, 5], 5, 4, 3⟩,
  ⟨6, [4, 5], 5, 4, 3⟩]

/-- Each order-seven possibility admits a short hit or a valid pair of arities. -/
theorem seven_data_ok : sevenOK sevenRows = true := by decide +kernel

/-- Every pair of distinct nonzero companions hits the order-nine target. -/
theorem nine_data_ok : nineOK = true := by decide +kernel

end Erdos361.Certificates.Row16G15Small
