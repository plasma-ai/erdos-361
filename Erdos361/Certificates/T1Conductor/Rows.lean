module

public import Mathlib.Basic.Real.Basic

/-! # Physical input rows for the upper-cutoff conductor certificates -/

@[expose] public section

namespace Erdos361.Certificates.T1Conductor

/-- The two word bounds and site caps used by the upper-cutoff conductor certificates. -/
structure WordRows (e b : ℕ) (s C : ℝ) (u : ℕ → ℝ) : Prop where
  /-- Every class has nonnegative mass. -/
  nonneg : ∀ r, 0 ≤ u r
  /-- Every class has mass at most the cutoff. -/
  site : ∀ r, u r ≤ s
  /-- The target has zero mass. -/
  absent : u b = 0
  /-- The minimum and hole bounds for a word with positive-mass labels. -/
  word : ∀ rs : List ℕ, (∀ r ∈ rs, 0 < u r) → rs.sum % e = b →
    (rs.map u).sum ≤ (rs.length : ℝ) * s - 1 + C ∧
    u 0 + (rs.map u).sum ≤ s + max 0 ((rs.length : ℝ) * s - 1)

end Erdos361.Certificates.T1Conductor
