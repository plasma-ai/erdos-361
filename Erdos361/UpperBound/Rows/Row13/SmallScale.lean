module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row13.Deletion
import Erdos361.UpperBound.Rows.Row13.LowScale
import Erdos361.UpperBound.Rows.Row13.SevenProfile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith

/-! # The quarter bound through the three-window scale range -/

@[expose] public section

open Filter

namespace Erdos361

/-- At a positive minimum scale through `s/3`, row 13 holds along the profile. -/
theorem row13_profile_small_positive {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 < a)
    (hs0 : 1 / 3 ≤ s) (hs1 : s ≤ 2 / 5) (has : a ≤ s / 3) :
    P s ≤ s / 4 := by
  by_contra! h
  obtain ⟨b, C, F, ℓ, hC0, hCsize, hCmiss, hb, hbudget, hℓ, hℓ₁, hF, htail⟩ :=
    row13_lowScale_orderSeven hP hS ha hs0 hs1 (by linarith) h
  exact (not_le.mpr h) (row13_orderSeven_profile C F hP ha.le (by linarith)
    hs0 hs1 hbudget hℓ hℓ₁ hC0 hCsize hCmiss hb hF htail)

/-- At minimum scales through `s/3`, row 13 holds, including the vanishing minimum
case by deletion. -/
theorem row13_smallScale {s : ℝ} (hs0 : 1 / 3 ≤ s) (hs1 : s ≤ 2 / 5) :
    ScaledPrefixBound 30 s (s / 4) 0 (s / 3) := by
  refine Shared.scaledPrefixBound_of_profiles fun U S P a hP hS ha _ has hexcess => ?_
  rcases ha.eq_or_lt with rfl | ha
  · let ε := min (s / 6) ((P s - s / 4) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hεs : ε ≤ s / 3 := (min_le_left ..).trans (by linarith)
    have hεP : ε < P s - s / 4 := (min_le_right ..).trans_lt (by linarith)
    obtain ⟨S', P', hP', hmin', hmass⟩ := exists_deletedProfile hP (hS.mono fun _ h => h.2) hε
    have hS' : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S' n) :=
      (hS.mono fun _ h => h.1).and hmin'
    have h := row13_profile_small_positive hP' hS' hε hs0 hs1 hεs
    linarith [hmass s]
  · exact (not_le.mpr hexcess) (row13_profile_small_positive hP hS ha hs0 hs1 has)

end Erdos361
