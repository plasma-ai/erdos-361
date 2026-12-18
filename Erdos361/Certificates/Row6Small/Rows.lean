module

public import Erdos361.Certificates.Row6PairCap.Classes
public import Erdos361.UpperBound.Rows.T7.LevPrefix

/-! # The rows of the row 6 small-scale cells

For a profile `P` with least scale `a` at cutoff `s = 37/84`, suppose the multiples `p a` are
actual periods. `SmallRows` requires that `P` vanish up to the least scale, be nondecreasing
and `1`-Lipschitz, and satisfy the Lev prefix bound `P(t) ≤ G(t)` for `t > 0`. It also requires
the single-window bound and monotonicity of windows for each period `p a`, and the truncated
pair cap of each class at the periods `p a < 1`. -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

open Row6PairCap (smallClasses)

/-- The rows of the small-scale cells at the least scale `a` for the profile `P`. -/
structure SmallRows (a : ℝ) (P : ℝ → ℝ) : Prop where
  /-- The profile vanishes up to the least scale. -/
  zero : ∀ t ≤ a, P t = 0
  /-- The profile is nondecreasing. -/
  mono : Monotone P
  /-- The profile is `1`-Lipschitz. -/
  lipschitz : ∀ t t', t ≤ t' → P t' - P t ≤ t' - t
  /-- The Lev prefix bound `G(t)`. -/
  lev : ∀ t, 0 < t → P t ≤ T7.levPrefix (5 / 42) (19 / 84) 0 t
  /-- A window of the period `p a` at a cutoff `t` with `2t ≤ 1 + p a` carries at most half the
  period. -/
  half : ∀ (p : ℕ) (t : ℝ), 1 ≤ p → 0 ≤ t → 2 * t ≤ 1 + p * a →
    P t - P (t - p * a) ≤ p * a / 2
  /-- The windows of the period `p a` are nondecreasing. -/
  window : ∀ (p : ℕ) (t t' : ℝ), 1 ≤ p → t ≤ t' →
    P t - P (t - p * a) ≤ P t' - P (t' - p * a)
  /-- The pair cap of each class `(l, C)` with `l ≤ a` at the periods `p a < 1`. -/
  pair : ∀ lC ∈ smallClasses, (lC.1.val : ℝ) ≤ a → ∀ (p : ℕ) (u v : ℝ), 1 ≤ p → p * a < 1 →
    0 ≤ u → 0 ≤ v → u + v ≤ min ((1 + p * a) / 2) (lC.2.val + 3 * (p * a) / 2) →
    P u - P (u - p * a) + (P v - P (v - p * a)) ≤ p * a / 2

end Erdos361.Certificates.Row6Small
