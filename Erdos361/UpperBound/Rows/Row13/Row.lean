module

public import Erdos361.UpperBound.Rows.T1.Assembly
import Erdos361.UpperBound.Rows.Row13.Large
import Erdos361.UpperBound.Rows.Row13.SmallScale
import Erdos361.UpperBound.Rows.T1.Anchor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 13 of the middle upper-bound table -/

@[expose] public section

open Filter

namespace Erdos361

/-- The quarter bound holds throughout the interior cutoff range and at both endpoints. -/
theorem row13_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 1 / 3 ≤ s) (hs1 : s ≤ 2 / 5) : P s ≤ s / 4 := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun n =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n)
  have interior (t : ℝ) (ht0 : 1 / 3 < t) (ht1 : t < 2 / 5) : P t ≤ t / 4 := by
    rcases le_or_gt a (t / 3) with h | h
    · exact (row13_smallScale ht0.le ht1.le).profile_le hP hS ha h
    · exact Row13.profile_le_large hP hS ht0 ht1 h
  rcases eq_or_lt_of_le hs0 with rfl | hs0
  · have h := T1.profile_le_third hP (hS.mono fun _ hn => ⟨(by decide : 6 ∣ 30).trans hn.1, hn.2⟩)
    linarith
  rcases lt_or_eq_of_le hs1 with hs1 | rfl
  · exact interior s hs0 hs1
  · by_contra! h
    let ε := min (1 / 60) ((P (2 / 5) - (2 / 5) / 4) / 2)
    have hε : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε' : ε ≤ 1 / 60 := min_le_left ..
    have hgap : ε ≤ (P (2 / 5) - (2 / 5) / 4) / 2 := min_le_right ..
    have hsite := Shared.profile_sub_le hP.toIsProfile (sub_le_self (2 / 5 : ℝ) hε.le)
    linarith [interior (2 / 5 - ε) (by linarith) (by linarith)]

/-- The quarter bound on multiples of thirty in the full row 13 cutoff interval. -/
theorem row13_scaled {s : ℝ} (hs0 : 1 / 3 ≤ s) (hs1 : s ≤ 2 / 5) :
    ScaledPrefixBound 30 s (s / 4) 0 s :=
  Shared.scaledPrefixBound_of_profiles fun _ _ _ _ hP hS _ _ _ hbad =>
    hbad.not_ge (row13_profile_le hP hS hs0 hs1)

/-- Row 13 of the middle upper-bound table follows from the deletion argument. -/
theorem row13_holds : (⟨30, 1 / 3, 2 / 5, 1 / 4, 0⟩ : MiddleRow).Holds := by
  apply T1.middleRow_of_scaled (by norm_num) (by norm_num)
  · intro s hs _
    norm_num at hs ⊢
    linarith
  · intro s hs ht
    norm_num at hs ht ⊢
    convert row13_scaled hs ht using 1
    ring

end Erdos361
