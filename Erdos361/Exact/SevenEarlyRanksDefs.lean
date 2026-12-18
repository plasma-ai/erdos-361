module

public import Erdos361.Exact.SevenEarlyRate

/-! # The rank integral for the order-seven ramp below eight twenty-sevenths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Displace the ten successive cutoffs by the least scale. The final
interval runs up to the full cutoff. -/
noncomputable def sevenEarlyCut (s a ell : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if 10 ≤ i then s - a else max 0 (ell / ((11 - i : ℕ) : ℝ) - a)

/-- Count widths separately below and above the end of the two-label region. -/
noncomputable def sevenEarlyIntegral (s a ell : ℝ) (e : ℕ) : ℝ :=
  let cut := sevenEarlyCut s a ell
  let D := max 0 (2 * ell - 1 - a)
  (∑ i ∈ Finset.range 10, min (sevenEarlyRate e (10 - i)) (2 / e) *
    (min D (cut (i + 1)) - min D (cut i))) +
  ∑ i ∈ Finset.range 10, sevenEarlyRate e (10 - i) *
    (max 0 (cut (i + 1) - D) - max 0 (cut i - D))

end Erdos361.Reciprocal
