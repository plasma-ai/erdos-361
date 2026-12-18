module

public import Erdos361.Exact.FourthProfileZeroData
import Erdos361.Exact.FourthProfileZeroCensus
import Erdos361.Exact.FourthProfileZeroCharge
import Erdos361.Exact.FourthProfileZeroConductor
import Erdos361.Exact.FourthProfileZeroFixedLarge
import Erdos361.Exact.FourthProfileZeroGcd
import Erdos361.Exact.FourthProfileZeroLower
import Erdos361.Exact.FourthProfileZeroOrdinary
import Erdos361.Exact.FourthProfileZeroRigid
import Erdos361.Exact.FourthProfileZeroSmall
import Erdos361.Exact.FourthProfileZeroUpper
import Erdos361.UpperBound.MiddleGluing
import Erdos361.UpperBound.Rows.Row0.CentralAssembly
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.NormNum

/-! # Small minimum at the fourth join on multiples of 60060 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Below scale one tenth the only equality profile is the order-nine tie.
Its nonzero occupied label is a unit with onset one sixth. -/
theorem fourth_profile_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (hu : a < 1 / 10) (hm : 1 / 30 ≤ P (7 / 30)) :
    P (7 / 30) = 1 / 30 ∧ (∀ᶠ n in U, ¬ 9 ∣ n) ∧
      ∃ μ lam : ZMod 9 → ℝ, LabelProfile U S (7 / 30) 9 μ lam ∧ μ 0 = 7 / 30 ∧
        ∃ r : ZMod 9, IsUnit r ∧ (∀ᶠ n : ℕ in U, (n : ZMod 9) = 6 * r) ∧
          μ r = 7 / 30 - 1 / 6 ∧ lam r = 1 / 6 := by
  have hd := hS.mono fun _ hn => hn.1
  have hthreshold : MiddleThreshold 60060 (7 / 30) (1 / 30) := by
    have h := (middleRow_point_iff 60060 (7 / 30) (1 / 30)).mp Row0.holds
    norm_num at h
    exact h
  have heq := le_antisymm (Shared.profileLeOfThreshold U S P 60060 _ _ hP.toIsProfile
    (by norm_num) (hd.and hP.omits) hthreshold) hm
  by_cases ht : ∃ (e : ℕ) (c : ℚ), Certificates.SmallScale.conductor e = some c ∧
      LabelTail U S e 0 (c : ℝ)
  · obtain ⟨_, _, hc, ht⟩ := ht
    exact fourth_profile_zero_conductor hP hd heq hc ht
  have D : FourthZeroData U S P a :=
    ⟨hP, hS, ha, hu, heq, fourth_profile_zero_gcd hP hd hm,
      fun {e c} hc ht' => ht ⟨e, c, hc, ht'⟩, fourth_profile_zero_census⟩
  exfalso
  rcases le_total a (11 / 1000) with h | hlo
  · exact fourth_profile_zero_small D h
  rcases le_total a (2 / 45) with h | hmid
  · have hrig : FourthZeroRigid U S := by
      intro e g _ hg hgx
      exact fourth_zero_rigid D hlo h hg hgx
    exact fourth_profile_zero_ordinary D hlo h hrig
  rcases lt_or_ge a (7 / 125) with h | hhi
  · exact fourth_profile_zero_lower D hmid h
  rcases lt_or_ge a (1 / 16) with h | h
  · exact fourth_profile_zero_fixed_large D hhi h
  exact fourth_profile_zero_upper D h

end Erdos361.Reciprocal
