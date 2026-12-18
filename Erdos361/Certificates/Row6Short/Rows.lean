module

public import Erdos361.UpperBound.Rows.T7.LevPrefix

/-! # The rows of the row 6 short-period cells

For a profile `P` at the cutoff `s = 37/84`, let `Y` be the scale of an actual period whose
multiples are actual periods. `ShortRows` requires that `P` be nonnegative and vanish at
nonpositive arguments. It also requires the Lev prefix bound `P(t) ≤ G(t)` for `t > 0`, the
site bound `P(t) ≤ t₊` and the pair inequality at every period `p Y < 1`. -/

@[expose] public section

namespace Erdos361.Certificates.Row6Short

/-- The rows of the short-period cells at the period scale `Y` for the profile `P`. -/
structure ShortRows (Y : ℝ) (P : ℝ → ℝ) : Prop where
  /-- The profile is nonnegative. -/
  nonneg : ∀ t, 0 ≤ P t
  /-- The profile vanishes at nonpositive arguments. -/
  zero : ∀ t ≤ 0, P t = 0
  /-- The Lev prefix bound `G(t)`. -/
  lev : ∀ t, 0 < t → P t ≤ T7.levPrefix (5 / 42) (19 / 84) 0 t
  /-- The site bound. -/
  site : ∀ t, P t ≤ max 0 t
  /-- The pair inequality at the period `p Y < 1`. -/
  pair : ∀ (p : ℕ) (u v : ℝ), 1 ≤ p → p * Y < 1 → 0 ≤ u → 0 ≤ v →
    u + v ≤ min ((1 + p * Y) / 2) (37 / 84 + 3 * (p * Y) / 2) →
    P u - P (u - p * Y) + (P v - P (v - p * Y)) ≤ p * Y / 2

end Erdos361.Certificates.Row6Short
