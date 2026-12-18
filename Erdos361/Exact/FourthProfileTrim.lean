module

public import Erdos361.Exact.FourthProfileDefs
import Erdos361.Exact.FourthProfileTrimWhole
import Erdos361.Exact.FourthProfileTrimOdd
import Erdos361.Exact.FourthProfileTrimWindow
import Erdos361.Exact.FourthProfileTrimShort
import Erdos361.UpperBound.Anchors.Trim

/-! # The four profiles at seven thirtieths for minima at least one tenth -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Above two fifteenths the full prefix gives the two intervals
and the odd progression. At smaller minima the mixed window and
the shorter prefix force the two bands of order nine. -/
theorem fourth_profile_trim {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (ha : 1 / 10 ≤ a)
    (hm : 1 / 30 ≤ P (7 / 30)) : P (7 / 30) = 1 / 30 ∧ FourthJoinShape U S P := by
  have h₆ := hS.mono fun _ h => And.intro ((by decide : 6 ∣ 420).trans h.1) h.2
  have he := le_antisymm ((Anchors.trim a).profile_le hP h₆ ha le_rfl) hm
  refine ⟨he, ?_⟩
  rcases le_or_gt a (2 / 15) with hu | hu
  · obtain ⟨ht, hp⟩ := fourth_trim_short_prefix hP hS ha hu he
    exact Or.inr (Or.inr (Or.inr (fourth_profile_trim_short hP hS ha ht he hp)))
  rcases fourth_trim_whole hP hS hu he with h | h | ⟨h, hodd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (fourth_trim_odd hP h he hodd)))

end Erdos361.Reciprocal
