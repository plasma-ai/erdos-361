module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.Windows

/-! # Small minimum scales up to nineteen sixtieths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Equality at the cutoff with a positive loss in the zero class. -/
structure SevenLateData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)
  ha : 0 ≤ a
  hb : a < 2 / 15
  hl : 256 / 825 ≤ s
  hu : s ≤ 19 / 60
  hm : P s = (2 * s - 1 / 6) / 7
  h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 < s

/-- Common threshold for the two interleaved pairs. -/
noncomputable def sevenLateHeight (a s : ℝ) : ℝ :=
  1 - 2 * s + min (3 * a / 4) (max 0 (4 * s - 1 - 5 * a / 2))

def SevenLateCap (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ) : Prop :=
  ∀ {y : ℕ → ℕ} {Y u : ℝ}, IsActualPeriod U S y Y → 0 ≤ u → u ≤ s →
    2 * (u + s) ≤ 1 + Y → u + s - 3 * Y / 2 ≤ sevenLateHeight a s →
    windowMass P Y u + windowMass P Y s ≤ Y / 2

end Erdos361.Reciprocal
