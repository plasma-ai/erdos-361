module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Prefix
import Erdos361.UpperBound.Anchors.A5.Small
import Erdos361.UpperBound.Anchors.A5.Terminal
import Erdos361.UpperBound.Anchors.A5.UnitOne
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith

/-! # Anchor A5

On eventual multiples of `420`, a least member of scale `a ≥ 17/133` gives `P(37/84) ≤ 3/28`. On
`[17/133, 19/140]` the donor mass `p = P(a + W)`, `W = (1 - 7a)/3`, is either at most `W/4` (the
light donor) or above it (the heavy donor, whose only surviving type `(1,1)` is the unit donor);
the centred shell covers `[19/140, 1/7]` and the upper scales cover `a ≥ 1/7`. -/

@[expose] public section

namespace Erdos361.A5

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The terminal scales.** On `17/133 ≤ a ≤ 19/140`, `P(37/84) ≤ 3/28`. -/
theorem profile_le_terminal (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 17 / 133 ≤ a) (ha₂ : a ≤ 19 / 140) : P (37 / 84) ≤ 3 / 28 := by
  by_contra! hm
  rcases le_or_gt (P (a + (1 - 7 * a) / 3)) ((1 - 7 * a) / 12) with hp | hp
  · exact lightDonor hP h420 ha₁ ha₂ hm hp
  · exact unitOne hP h420 ha₁ ha₂ hm hp

/-- **Anchor A5.** On eventual multiples of `420` with `a ≥ 17/133`, `P(37/84) ≤ 3/28`. -/
theorem profile_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 17 / 133 ≤ a) : P (37 / 84) ≤ 3 / 28 := by
  rcases le_total a (19 / 140) with h₁ | h₁
  · exact profile_le_terminal hP h420 ha h₁
  rcases le_total a (1 / 7) with h₂ | h₂
  · exact profile_le_centered hP h420 h₁ h₂
  · exact profile_le_upper hP h420 h₂

/-- **Anchor A5** as a prefix bound on multiples of `420` for `17/133 ≤ a ≤ 1`. -/
theorem scaledPrefixBound : ScaledPrefixBound 420 (37 / 84) (3 / 28) (17 / 133) 1 := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha _ hex
  have h := profile_le hP (hS.mono fun _ hn => hn.1) ha
  linarith

end Erdos361.A5
