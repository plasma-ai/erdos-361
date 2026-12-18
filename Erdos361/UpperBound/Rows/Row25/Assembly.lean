module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Assemble the scale ranges of middle row 25

Every scale bound holds on all multiples of `4620`, so the row needs no split on whether `13`
divides `n`. Trim (Anchor A13) covers minima from `1/10` on; the other ranges enter as the
fields of `Inputs`. With `z = a/s`, the lower wedge ends and the upper ratio begins at
`z = 1593/8000`, and High begins at `z = 1/4`.
-/

@[expose] public section

namespace Erdos361.Row25

/-- The row-25 bound `(3s - 1/4)/13`. -/
noncomputable def bound (s : ℝ) : ℝ := 3 / 13 * s - 1 / 52

/-- The scale ranges of row 25 below the trim range. -/
structure Inputs : Prop where
  /-- The first-period Apéry integral. -/
  shallow : ∀ s : ℝ, 41 / 180 ≤ s → s ≤ 47 / 200 →
    ScaledPrefixBound 4620 s (bound s) 0 (1 / 200)
  /-- The six bands of `G22` with the receivers at orders 39 and 51. -/
  g22E : ∀ s : ℝ, 41 / 180 ≤ s → s ≤ 47 / 200 →
    ScaledPrefixBound 4620 s (bound s) (1 / 200) (1 / 40)
  /-- The lower wedge, up to `z = 1593/8000`. -/
  lowerWedge : ∀ s : ℝ, 41 / 180 ≤ s → s ≤ 47 / 200 →
    ScaledPrefixBound 4620 s (bound s) (1 / 40) (1593 / 8000 * s)
  /-- The upper ratio, up to `z = 1/4`. -/
  upperRatio : ∀ s : ℝ, 41 / 180 ≤ s → s ≤ 47 / 200 →
    ScaledPrefixBound 4620 s (bound s) (1593 / 8000 * s) (s / 4)
  /-- High scales from `s/4` to `1/10`. -/
  high : ∀ s : ℝ, 41 / 180 ≤ s → s ≤ 47 / 200 →
    ScaledPrefixBound 4620 s (bound s) (s / 4) (1 / 10)

/-- Trim covers minima from `1/10` to the cutoff, since `max (1/30) (s - 1/5)` lies below the
row bound, with equality at both ends of the row. -/
theorem scaled_trim {s : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) :
    ScaledPrefixBound 4620 s (bound s) (1 / 10) s := by
  refine ((Anchors.trim_le_max s s).restrict (by norm_num)).mono ?_ le_rfl le_rfl
  unfold bound
  exact max_le (by linarith) (by linarith)

/-- The six ranges cover every scale up to the cutoff. -/
theorem scaled_all (h : Inputs) {s : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) :
    ScaledPrefixBound 4620 s (bound s) 0 s := by
  apply ScaledPrefixBound.of_cover
  intro a ha₀ has
  rcases le_or_gt a (1 / 200) with h₁ | h₁
  · exact ⟨_, _, ha₀, h₁, h.shallow s hs hs'⟩
  rcases le_or_gt a (1 / 40) with h₂ | h₂
  · exact ⟨_, _, h₁.le, h₂, h.g22E s hs hs'⟩
  rcases le_or_gt a (1593 / 8000 * s) with h₃ | h₃
  · exact ⟨_, _, h₂.le, h₃, h.lowerWedge s hs hs'⟩
  rcases le_or_gt a (s / 4) with h₄ | h₄
  · exact ⟨_, _, h₃.le, h₄, h.upperRatio s hs hs'⟩
  rcases le_or_gt a (1 / 10) with h₅ | h₅
  · exact ⟨_, _, h₄.le, h₅, h.high s hs hs'⟩
  · exact ⟨_, _, h₅.le, has, scaled_trim hs hs'⟩

/-- **Row 25.** The scale ranges give `(3s - 1/4)/13` on multiples of `4620` for every
`41/180 ≤ s ≤ 47/200`. -/
theorem holds_of_inputs (h : Inputs) : (⟨4620, 41 / 180, 47 / 200, 3 / 13, -1 / 52⟩ : MiddleRow).Holds := by
  intro s hs hs'
  simp only at hs hs' ⊢
  push_cast at hs hs' ⊢
  have hrow := (scaled_all h hs hs').middleThreshold le_rfl le_rfl (by linarith) (by linarith)
    (by unfold bound; linarith)
  convert hrow using 2
  unfold bound
  ring

end Erdos361.Row25
