module

public import Erdos361.Certificates.LowBandsDense.Band5FastEnumeration

/-! # Normalized order and target pairs for the Band 5 scan -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5FastEnumeration

/-- The full shifted orders and normalized targets left by the Band 5 quotient proof. -/
def targets : List (ℕ × ℕ) :=
  [(8, 4), (9, 3), (16, 4), (16, 8), (17, 1), (18, 6), (19, 1), (22, 2),
    (23, 1), (24, 12), (25, 5), (26, 2), (27, 3), (27, 9), (29, 1), (31, 1),
    (32, 4), (32, 8), (32, 16), (33, 3), (34, 2), (36, 12), (37, 1)]

/-- The pair list is exhaustive under the order and divisibility restrictions. -/
theorem targets_iff : ∀ d ∈ List.range 38, ∀ b ∈ List.range 38,
    (d, b) ∈ targets ↔ 8 ≤ d ∧ ¬ d ∣ 420 ∧ d ≠ 11 ∧ d ≠ 13 ∧
      b ∣ d ∧ b < d ∧ Nat.gcd d 420 ∣ b := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5FastEnumeration
