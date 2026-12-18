module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.Anchors.A4.Wedge
import Erdos361.UpperBound.Anchors.A4.WedgeClip
import Erdos361.UpperBound.Anchors.A4.WedgeShoulder
import Erdos361.UpperBound.Anchors.A4.WedgeTwoTwo
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Anchor A4 on the wedge: the assembly

At `u = 59/140`, `B = 1/10` on multiples of 420 with excess and `7/60 ≤ a ≤ 23/196`, the donor
has a limiting maximum and an eventual type. Its type is `(2,2)` or has `d = 1` and `3 ≤ j ≤ 5`
(`donorType_wedge`). The parity path excludes `(2,2)`, the clipped donor excludes `(1,4)` and
`(1,5)`, and the upper shoulder excludes `(1,3)`. So `P(59/140) ≤ 1/10` on the wedge
(`profile_le_wedge`). -/

@[expose] public section

open Filter Topology

namespace Erdos361.A4

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Anchor A4 on the wedge.** At `u = 59/140` on eventual multiples of 420 with
`7/60 ≤ a ≤ 23/196`, `P(59/140) ≤ 1/10`. -/
theorem profile_le_wedge (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 7 / 60 ≤ a) (ha₂ : a ≤ 23 / 196) : P (59 / 140) ≤ 1 / 10 := by
  by_contra hB
  push Not at hB
  have ha₀ : 0 < a := by linarith
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  unfold shellVacancy at hL hp
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  -- The donor's limiting maximum.
  obtain ⟨β, -, -, hβ⟩ := boundedTendsto U (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n)
    0 1 (by
      filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine ⟨by positivity, (div_le_one hn').mpr ?_⟩
      have := donorSup_le_cutoff (S n) n
      unfold donorCutoff at this
      exact_mod_cast (show (donor (S n) n).sup id ≤ n by omega))
  -- The donor's eventual type.
  have hcard := donorCard_tendsto hP ha₀ (by linarith)
  have hext := donor_extrema hcard hp₀
  obtain ⟨d, j, ρ, -, -, -, -, hType, -⟩ := levLimitingBlock U (fun n => donor (S n) n)
    (fun n => leastPositive (S n)) (fun n => (donor (S n) n).sup id) _ a _ hP.le_atTop hext
    hcard hp₀ hP.scale (donorSpan_tendsto hP.scale hβ (hext.mono fun _ h => h.1))
  have hType' : DonorType U S d j := hType.mono fun _ h => ⟨h.1, h.2.1⟩
  rcases donorType_wedge hP h420 hB ha₁ ha₂ hβ hType' with ⟨rfl, rfl⟩ | ⟨rfl, hj₁, hj₂⟩
  · exact not_donorType_two_two_wedge hP h420 hB ha₁ ha₂ hβ hType'
  rcases hj₁.eq_or_lt with rfl | hj₁
  · exact not_donorType_one_three_wedge hP h420 hB ha₁ ha₂ hβ hType'
  exact not_donorType_productFour_wedge hP h420 hB ha₁ ha₂ hβ (by omega) hType'

end Erdos361.A4
