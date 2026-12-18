module

public import Erdos361.Exact.LongThirdData

/-! # Equality on the plateau starting at three eighths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A competitive prefix leaves a gap to the right. The upper
endpoint of the gap depends on divisibility by eleven. -/
structure EighthPlateauData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)
  hl : 3 / 8 ≤ s
  hu : s < 23 / 60
  ha : 0 < a
  hm : P s = 1 / 12
  hgap : ∃ B : ℝ, s < B ∧ P B = 1 / 12

/-- The interval or the first band of order eight is full. -/
def EighthPlateauShape (P : ℝ → ℝ) : Prop :=
  P (1 / 3) - P (1 / 4) = 1 / 12 ∨ P (1 / 8) - P (1 / 9) = 1 / 72

end Erdos361.Reciprocal
