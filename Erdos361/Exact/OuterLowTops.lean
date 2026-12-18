module

public import Erdos361.Exact.OuterLowData
import Erdos361.Exact.OuterLowTopsBounds
import Erdos361.Exact.OuterLowTopsStrict

/-! # Two-class reduction at bounded orders in bands six through nine -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ} {k : ℕ}

/-- A small top order or a dense label at a small shifted order gives
a two-class prefix throughout the range from the join to the reciprocal. -/
theorem outer_low_tops (D : OuterLowData U S P a t k)
    {d : ℕ} [NeZero d] (hd : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n)
    (hc : (d < (if k = 9 then 40 else 44) ∧ ∀ᶠ n : ℕ in U,
      Support d k (rowResidues (S n) d ⌊t * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊t * n⌋₊) k (n : ZMod d)) ∨
      (d < (if k ≤ 7 then 32 else 30) ∧ ∃ r : ZMod d, ∀ᶠ n : ℕ in U,
        leastPositive (S n) / d < 2 * (windowFiber (S n) (leastPositive (S n)) d
          ⌊t * n⌋₊ r).card)) : OuterProfileTwo U S t k :=
  outer_low_tops_of_caps outer_low_tops_strict_caps D hd hc

end Erdos361.Reciprocal
