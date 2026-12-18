module

public import Erdos361.Exact.ElevenProfileDefs
import Erdos361.Exact.ElevenProfileDense
public import Erdos361.Exact.ElevenProfileJoint
import Erdos361.Exact.ElevenProfileShort
import Erdos361.Exact.ElevenProfileSmall
import Erdos361.Exact.ElevenProfileSparse
import Erdos361.Exact.TenProfile
import Erdos361.UpperBound.Rows.Row20.Main
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two possible shapes at three tenths on multiples of 420

Equality with the geometric bound at the anchor forces the first
band to be full. A strict excess at the anchor forces full density
in the multiples of eleven.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row20

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The conductor estimate at equality supplies the sparse bound
needed for the small and middle minimum scales. -/
theorem eleven_profile_sparse (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 3 / 55 ≤ P (3 / 10)) (hex : benchmark < P anchor)
    (hloss : ¬ElevenFull U S 11) :
    ∀ t, 1 / 30 ≤ t → t ≤ right → P t ≤ sparseScore t := by
  intro t ht₀ ht₁
  apply le_of_not_gt
  intro hbig
  have h420 := hS.mono fun _ hn => hn.1
  obtain ⟨htail, hnot⟩ := eleven_profile_conductor hP h420 hm hex ht₀ ht₁ hbig
  exact hloss (eleven_profile_dense hP h420 hnot hm htail)

/-- At competitive mass a strict anchor excess forces all but a
vanishing fraction of the positive multiples of eleven to occur. -/
theorem eleven_profile_full (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 3 / 55 ≤ P (3 / 10)) (hex : benchmark < P anchor) :
    ElevenFull U S 11 := by
  by_contra hloss
  have hsparse := eleven_profile_sparse hP hS hm hex hloss
  rcases le_total a shortStart with ha | ha
  · exact eleven_profile_small hP hS hm hex hsparse ha hloss
  rcases le_total a middleStart with hb | hb
  · exact eleven_profile_short hP hS hm hex ha hb
  rcases le_total a highStart with hc | hc
  · exact eleven_profile_joint hP hS hm hex hsparse hb hc
  rcases le_total a exteriorStart with hd | hd
  · have hhigh := A15.highScaleBound
    exact hex.not_ge (ScaledPrefixBound.profile_le hhigh hP hS hc hd)
  rcases le_total a anchor with he | he
  · have htail := anchor_exterior lowerExterior A15.doubledGate
    exact hex.not_ge (htail.profile_le hP hS hd he)
  rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale anchor he] at hex
  norm_num [benchmark] at hex

/-- Every profile reaching the endpoint construction has its exact
limiting mass. It fills the first band or the multiples of eleven. -/
theorem eleven_profile (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 3 / 55 ≤ P (3 / 10)) :
    P (3 / 10) = 3 / 55 ∧ (P (1 / 10) - P (1 / 11) = 1 / 110 ∨ ElevenFull U S 11) := by
  have hrow := Row20.holds (3 / 10) (by norm_num) (by norm_num)
  have hbound := Shared.profileLeOfThreshold U S P 420 (3 / 10) _
    hP.toIsProfile (by norm_num) ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
  norm_num at hbound
  have heq := le_antisymm hbound hm
  refine ⟨heq, ?_⟩
  rcases le_or_gt (P anchor) benchmark with ha | ha
  · have h := Shared.profile_sub_le hP.toIsProfile (by norm_num : (921 : ℝ) / 3080 ≤ 3 / 10)
    unfold anchor benchmark at ha
    exact Or.inl (ten_profile_of_tail hP hS heq (by linarith))
  · exact Or.inr (eleven_profile_full hP hS hm ha)

end Erdos361.Reciprocal
