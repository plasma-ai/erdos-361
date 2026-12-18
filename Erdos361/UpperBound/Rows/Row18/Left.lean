module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A7.Main
import Erdos361.UpperBound.Rows.Row18.LeftMiddle
import Erdos361.UpperBound.Rows.Row18.LeftSmall
import Erdos361.UpperBound.Rows.T3.Truncate
import Mathlib.Tactic.Linarith

/-! # Row 18 on `[2/5, 5/12]`

On multiples of 210 with `s ∈ [2/5, 5/12]`, every standing profile of positive scale `a` has
`P(s) ≤ s/4`: by the half pair at small minima `a ≤ s/4` (`Row18.profile_le_small`), by triples
and Lev at middle minima `s/4 ≤ a ≤ s/3` (`Row18.profile_le_middle`), and by anchor A7 at large
minima `a ≥ s/3`. Truncation (`T3.scaledPrefixBound_of_pos`) extends the bound to scale zero. -/

@[expose] public section

namespace Erdos361.Row18

/-- **Row 18 on `[2/5, 5/12]` along profiles.** On multiples of 210 with `s ∈ [2/5, 5/12]`, a
standing profile of positive scale has `P(s) ≤ s/4`. -/
theorem profile_le_left {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 2 / 5 ≤ s) (hhi : s ≤ 5 / 12) (ha : 0 < a) : P s ≤ s / 4 := by
  have h210 := hS.mono fun _ hn => hn.1
  rcases le_total a (s / 4) with h | h
  · exact profile_le_small hP h210 hlo hhi ha h
  rcases le_total a (s / 3) with h' | h'
  · exact profile_le_middle hP h210 hlo hhi h h'
  · exact A7.profile_le hP (hS.mono fun _ hn => ⟨(by decide : 6 ∣ 210).trans hn.1, hn.2⟩) hlo
      hhi h'

/-- **Row 18 on `[2/5, 5/12]`.** On multiples of 210, the quarter bound `s/4` holds for every
least positive member of scale at most `s`. -/
theorem scaledPrefixBound_left {s : ℝ} (hlo : 2 / 5 ≤ s) (hhi : s ≤ 5 / 12) :
    ScaledPrefixBound 210 s (s / 4) 0 s :=
  T3.scaledPrefixBound_of_pos (by linarith) fun _ _ _ _ hP hS ha _ hbad =>
    hbad.not_ge (profile_le_left hP hS hlo hhi ha)

end Erdos361.Row18
