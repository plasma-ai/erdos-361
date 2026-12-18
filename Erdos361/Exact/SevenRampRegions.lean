module

public import Mathlib.Basic.Real.Basic

/-!
# Tests for a positive minimum on the order-seven ramp

Each test gives a range of cutoffs and minimum scales where the
corresponding profile bound falls strictly short of the ramp.
-/

@[expose] public section

namespace Erdos361.Reciprocal

noncomputable def rampMass (s : ℝ) : ℝ := (3 * s - 1 / 2) / 7

/-- The largest endpoint where the reversed windows cover the prefix
and satisfy both pair constraints. -/
noncomputable def rampEnd (s a : ℝ) (k : ℕ) : ℝ :=
  min (min s (((k : ℝ) + 1) * a))
    (min ((1 + (2 * (k : ℝ) - 1) * a) / 4) ((s + ((k : ℝ) + 1 / 2) * a) / 2))

def RampWidth (s a : ℝ) (k : ℕ) : Prop :=
  k * a / 4 + (s - rampEnd s a k) < rampMass s

def RampReflection (s a : ℝ) (k : ℕ) : Prop :=
  k * a / 4 + max (s - (1 / 2 - a)) (1 / 2 - a - rampEnd s a k) < rampMass s

def RampCentral (s a : ℝ) : Prop :=
  let p := (1 + a) / 2 - s
  let b := p + 2 * a
  4 * a < s ∧ s ≤ 5 * a ∧ 5 * s - 1 ≤ 13 * a ∧ 7 * a ≤ 4 * s - 1 ∧
    3 * s - 3 * a ≤ 1 + a ∧ 1 / 2 - a ≤ s ∧
    2 * a + max 0 (p - a) + max (1 / 3 - b) (s - a - 1 / 3) < 2 * rampMass s

def RampDonor (s a : ℝ) : Prop :=
  let t := 1 / 3 + rampMass s
  1 / 9 ≤ a ∧ a ≤ 1 / 7 ∧ 37 / 84 < t ∧ 13 - 24 * t < 19 * a ∧ 7 - 9 * t < 25 * a

def RampDouble (s a : ℝ) : Prop :=
  1 / 7 ≤ a ∧ a < 3 * rampMass s / 2

def RampEarly (s a : ℝ) : Prop :=
  s / 3 ≤ a ∧ s ≤ 5 / 12

def RampLate (s a : ℝ) : Prop :=
  5 / 36 ≤ a ∧ 5 / 12 ≤ s ∧ s < 27 / 64

def RampHigh (s a : ℝ) : Prop :=
  3 * rampMass s / 2 ≤ a ∧
    max (2 * s - 1 / 2) (1 / 2 - a) +
      min (s - 2 * a) (max (1 - 5 * a) (2 * s + a - 1) / 2) < 4 * rampMass s

def RampTriple (s a : ℝ) : Prop :=
  let m := rampMass s
  let d := max 0 (4 * s - 1 - 6 * a) / 7
  let q := 2 * a - 2 * m + d
  let B := a / 2 + (s - 2 * a) / 7
  let g₁ := 2 * m - 3 * a / 2 - 2 * (s - 3 * a) / 7
  let g₂ := 2 * m - 3 * a / 2 - d / 2 - 3 * q / 2
  m ≤ a ∧ a ≤ s / 3 ∧ 0 < g₁ ∧ 0 < g₂ ∧
    B + 6 * max 0 (4 * s - 1 - 5 * a - 7 * g₁) / 7 < m ∧
    B + 6 * max 0 (4 * s - 1 - 5 * a - 7 * g₂) / 7 < m

end Erdos361.Reciprocal
