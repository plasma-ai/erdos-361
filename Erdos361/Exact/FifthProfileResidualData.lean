module

public import Erdos361.Exact.FifthProfileData
public import Erdos361.UpperBound.Outer.LowBands.Band5Join

/-! # Large fifth-band top with the small fibers controlled through order 27 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

/-- A top quotient with at least 52 labels available, and no missing
order through 27 with a fiber more than half full. -/
def FifthLargeTop (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) : Prop :=
  (∀ᶠ n : ℕ in U, ∃ d, 52 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
    Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
    ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d)) ∧
  ∀ d : ℕ, 0 < d → d < 28 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
    ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
      leastPositive (S n) / d

end Erdos361.Reciprocal
