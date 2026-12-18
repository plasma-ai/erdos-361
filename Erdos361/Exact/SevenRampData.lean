module

public import Erdos361.UpperBound.General.Windows

/-! # Equality on the order-seven ramp at positive minimum scale -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

structure SevenRampData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n)
  ha : 0 < a
  has : a ≤ s
  hl : 2 / 5 < s
  hu : s < 11 / 24
  hm : P s = (3 * s - 1 / 2) / 7
  hend : P (11 / 24) < 1 / 8

/-- The two constraints ensure that a strict excess over half a
period forces three sevenths growth all the way to the endpoint. -/
def SevenRampCap (P : ℝ → ℝ) (a s : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + a → u + v - 3 * a / 2 ≤ s →
    windowMass P a u + windowMass P a v ≤ a / 2

end Erdos361.Reciprocal
