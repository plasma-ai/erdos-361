module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A5.Main
import Erdos361.UpperBound.Rows.T7.TriplePrefix
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 24: the class split and the bounds through 37/84

Row 24 is `P(s) ≤ (5s - 1)/11` on multiples of 420 for
`s ∈ [61/140, 4/9]`. Along an ultrafilter the targets are eventually multiples of 4620 or
eventually prime to 11. A bound `P(37/84) ≤ 3/28` gives row 24 on the whole ramp by inclusion
on `[61/140, 37/84]` and the site bound on `[37/84, 4/9]`, with equality at both ends. Row 6
supplies it on multiples of 4620, and anchor A5 on all multiples of 420 for `a ≥ 17/133`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

/-- **The class split.** Targets that are eventually multiples of 420 are eventually multiples
of 4620 or eventually prime to 11. -/
theorem eventually_class {U : Ultrafilter ℕ} (h420 : ∀ᶠ n in U, 420 ∣ n) :
    (∀ᶠ n in U, 4620 ∣ n) ∨ ∀ᶠ n in U, ¬ 11 ∣ n := by
  rcases U.em (fun n => 11 ∣ n) with h11 | h11
  · left
    filter_upwards [h420, h11] with n h₁ h₂
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h₁ h₂
  · exact Or.inr h11

/-- **Transport from 37/84.** A profile with `P(37/84) ≤ 3/28` has
`P(s) ≤ (5s - 1)/11` on the ramp: inclusion below `37/84` and the site bound above it, with
equality at `s = 61/140` and `s = 4/9`. -/
theorem profile_le_of_terminal {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s : ℝ} (hP : IsProfile l S P) (h : P (37 / 84) ≤ 3 / 28)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) : P s ≤ (5 * s - 1) / 11 := by
  have := T7.profile_le_of_le hP h s
  refine this.trans (max_le ?_ ?_) <;> linarith

/-- **The 4620 branch.** Row 6 gives row 24 on targets that are eventually
multiples of 4620. This is the only use of row 6. -/
theorem profile_le_4620
    (hrow6 : (⟨4620, 37 / 84, 37 / 84, 0, 3 / 28⟩ : MiddleRow).Holds)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) : P s ≤ (5 * s - 1) / 11 := by
  have h := (((middleRow_point_iff 4620 (37 / 84) (3 / 28)).mp hrow6).scaledPrefixBound a
    a).profile_le hP hS le_rfl le_rfl
  norm_num at h
  exact profile_le_of_terminal hP.toIsProfile h hs₀ hs₁

/-- **Large minima.** On multiples of 420 with `a ≥ 17/133`, the 37/84
terminal (anchor A5) gives row 24. -/
theorem profile_le_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 17 / 133 ≤ a)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) : P s ≤ (5 * s - 1) / 11 :=
  profile_le_of_terminal hP.toIsProfile (A5.profile_le hP h420 ha) hs₀ hs₁

end Erdos361.Row24
