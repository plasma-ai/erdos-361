module

public import Erdos361.UpperBound.Anchors.A15.DoubledGate
public import Erdos361.UpperBound.Anchors.A15.HighFirst
public import Erdos361.UpperBound.Anchors.A15.HighFourth
public import Erdos361.UpperBound.Anchors.A15.HighSeven
public import Erdos361.UpperBound.Anchors.A15.HighThird
public import Erdos361.UpperBound.Anchors.A15.HighThirdDonor

import Mathlib.Tactic.NormNum

/-! # The high scale cover with only the two physical donor seams retained -/

@[expose] public section

open Filter

namespace Erdos361.A15

open Row20 Shared

/-- The two diverging-order donor and receiver comparisons in the third strip. -/
def HighDonorCases : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    1223 / 23100 ≤ a → a ≤ anchor / 5 → benchmark < P anchor →
    let p := P (anchor - 4 * a)
    benchmark - 7 * a / 8 < p →
    ∀ (D : DonorGeometry U S a (anchor - 4 * a) p) (h : ℕ),
      D.parameter = 1 → ((D.step = 1 ∧ h = 16) ∨ (D.step = 3 ∧ h = 15)) →
      (h : ℝ) * a + ((h : ℝ) - 2) * D.span + 2 * D.step * p ≤ 1 →
      1 ≤ ((h : ℝ) + D.step) * a + 2 * D.span - 2 * D.step * p → False

/-- The doubled growth theorem and exact affine seams localize the third high strip. -/
theorem highThirdBound_of_donor (h : HighDonorCases) :
    ScaledPrefixBound 420 anchor benchmark (1223 / 23100) (anchor / 5) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS _ hal har hex
  have hpf := highThird_floor doubledGate hP hS hal har hex
  obtain ⟨D, j, hk, hcases, hlo, hhi⟩ := highThird_donor_of_floor hP hS hal har hpf
  exact h U S P a hP hS hal har hex hpf D j hk hcases hlo hhi

/-- All five high intervals follow from the two retained donor comparisons. -/
theorem highScaleBound_of_donor (h : HighDonorCases) : HighScaleBound := by
  apply highScaleBound_of_middle _ doubledGate
  apply ScaledPrefixBound.of_cover
  intro a hal har
  by_cases hs : a ≤ 1223 / 23100
  · exact ⟨_, _, hal, hs, highSecondBound_of_doubled doubledGate⟩
  by_cases ht : a ≤ anchor / 5
  · exact ⟨_, _, le_of_not_ge hs, ht, highThirdBound_of_donor h⟩
  · exact ⟨921 / 15400, _, by norm_num [anchor] at ht ⊢; linarith, har, highFourthBound doubledGate⟩

end Erdos361.A15
