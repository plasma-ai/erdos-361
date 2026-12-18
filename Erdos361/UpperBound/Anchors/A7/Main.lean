module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A7.Lev
import Erdos361.UpperBound.Anchors.A7.Small
import Mathlib.Tactic.Linarith

/-! # Anchor A7: the quarter bound at large minimum above two fifths

For every fixed `2/5 ≤ s ≤ 5/12`, a submonoid omitting a large multiple `n` of six, with least
positive member at least `s n / 3`, has at most `(s/4 + o(1)) n` members in `[1, s n]`. Rows 14
and 18 use it for their large-minimum ranges. -/

@[expose] public section

namespace Erdos361.A7

/-- **Anchor A7 along profiles.** A standing profile on multiples of six with `2/5 ≤ s ≤ 5/12`
and scale at least `s/3` has `P(s) ≤ s/4`. -/
theorem profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 2 / 5 ≤ s) (hs1 : s ≤ 5 / 12) (ha : s / 3 ≤ a) : P s ≤ s / 4 := by
  rcases le_total a (3 * s / 8) with ha' | ha'
  · exact profile_le_small hP hS hs0 hs1 ha ha'
  · exact profile_le_lev hP hS hs0 (by linarith) ha' (Or.inl hs1)

/-- **Anchor A7.** On multiples of six with `2/5 ≤ s ≤ 5/12`, the quarter bound `s/4` holds for
every least positive member of scale at least `s/3`. -/
theorem scaledPrefixBound {s : ℝ} (hs0 : 2 / 5 ≤ s) (hs1 : s ≤ 5 / 12) :
    ScaledPrefixBound 6 s (s / 4) (s / 3) 1 :=
  Shared.scaledPrefixBound_of_profiles fun _ _ _ _ hP hS _ ha _ hbad =>
    hbad.not_ge (profile_le hP hS hs0 hs1 ha)

end Erdos361.A7
