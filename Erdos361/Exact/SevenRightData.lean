module

public import Erdos361.UpperBound.Rows.Row17.Main
public import Erdos361.Exact.FinalLabelTransfer

/-! # Equality on the order-seven ramp starting at 13/36 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- Equality in Row 17, including the tie with the interval at 13/36. -/
structure SevenRightData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)
  ha : 0 ≤ a
  hl : 13 / 36 ≤ s
  hu : s < 2 / 5
  hm : P s = (3 * s - 1 / 2) / 7

/-- At the tie, the whole interval from one quarter to one third
is an alternative to the order-seven zero class. -/
def SevenRightShape (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (s : ℝ) : Prop :=
  (s = 13 / 36 ∧ P (1 / 3) - P (1 / 4) = 1 / 12) ∨
    ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam ∧ μ 0 = s

end Erdos361.Reciprocal
