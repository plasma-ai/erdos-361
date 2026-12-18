module

public import Erdos361.Exact.OuterProfileData
public import Erdos361.UpperBound.Outer.LowBands.Quotient

/-! # Low-band cutoffs and residual estimates -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

def outerLowMod (k : ℕ) : ℕ :=
  if k = 6 then 420 else if k = 7 then 840 else if k = 8 then 2520 else 27720

/-- The larger of the original cutoff and the join. -/
structure OuterLowData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a t : ℝ) (k : ℕ) : Prop where
  hP : StandingProfile U S P a
  hk : 6 ≤ k
  hk' : k ≤ 9
  hx : ∀ᶠ n in U, 0 < leastPositive (S n)
  hg : OuterGcd U S t
  hdiv : ∀ᶠ n : ℕ in U, outerLowMod k ∣ n
  hl : bandJoin k ≤ t
  hu : t < 1 / (k : ℝ)
  hs : a ≤ t
  hm : t / ((k : ℝ) + 3) ≤ P t
  hm' : t - 1 / ((k : ℝ) + 1) ≤ P t

/-- A large aperiodic quotient and sparse fibers through the join. -/
structure OuterLowResidual (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (k : ℕ) : Prop where
  top : ∀ᶠ n : ℕ in U, ∃ d : ℕ, (if k = 9 then 40 else 44) ≤ d ∧
    d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
    k * ((rowResidues (S n) d ⌊bandJoin k * n⌋₊).card - 1) + 2 ≤ d ∧
    (k = 6 → 45 * (rowResidues (S n) d ⌊bandJoin k * n⌋₊).card ≤ 8 * d)
  sparse : ∀ q : ℕ, 0 < q → q < (if k ≤ 7 then 32 else 30) →
    ∀ᶠ n : ℕ in U, q ∣ leastPositive (S n) → ¬ q ∣ n → ∀ r : ZMod q,
      2 * (windowFiber (S n) (leastPositive (S n)) q ⌊bandJoin k * n⌋₊ r).card ≤
        leastPositive (S n) / q

end Erdos361.Reciprocal
