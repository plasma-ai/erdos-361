module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Scaled

/-! # Assemble a middle row from bounds on its full scale range -/

@[expose] public section

namespace Erdos361.T1

/-- A collection of full-scale bounds on a row's cutoff interval gives the middle row. -/
theorem middleRow_of_scaled {row : MiddleRow} (hlo : (0 : ℝ) ≤ row.lo) (hhi : (row.hi : ℝ) ≤ 1)
    (hvalue : ∀ s : ℝ, (row.lo : ℝ) ≤ s → s ≤ (row.hi : ℝ) → 0 ≤ (row.slope : ℝ) * s + row.bias)
    (hbound : ∀ s : ℝ, (row.lo : ℝ) ≤ s → s ≤ (row.hi : ℝ) →
      ScaledPrefixBound row.divisor s ((row.slope : ℝ) * s + row.bias) 0 s) : row.Holds := by
  intro s hs ht
  exact (hbound s hs ht).middleThreshold le_rfl le_rfl (hlo.trans hs) (ht.trans hhi) (hvalue s hs ht)

end Erdos361.T1
