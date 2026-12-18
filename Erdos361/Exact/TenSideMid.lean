module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Exact.TenSideMidCentral
import Erdos361.Exact.TenSideMidDonor
import Erdos361.Exact.TenSideMidGrowth
import Erdos361.Exact.TenSideMidHoles
import Erdos361.Exact.TenSideMidLate
import Erdos361.Exact.TenSideMidLeft
import Erdos361.Exact.TenSideMidLeftTop
import Erdos361.Exact.TenSideMidMesh
import Erdos361.Exact.TenSideMidPower
import Erdos361.Exact.TenSideMidRight
import Erdos361.Exact.TenSideMidTerminal
import Erdos361.Exact.TenSideMidUpper
import Erdos361.Exact.TenSideSmallDoubled
import Erdos361.Exact.TenSideSmallStepDoubled
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Middle minima at the two order-ten transitions

On the ramp the doubled comparison between the short shells and
the terminal strips leaves one bracket on the left of 7/23.
The reflected holes exclude equality in that bracket. At the switch
the mesh, central grid and late bounds cover the full scale range.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Certificates.LevBranches

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem ten_side_mid_growth_left (D : TenSideMidRamp U S P a s) (hs : s ≤ 7 / 23)
    (ha : 91 / 1650 ≤ a) (hb : a ≤ 623 / 10000) : False := by
  obtain ⟨hgrow, hscore⟩ := ten_side_mid_growth D ha (by linarith) (by linarith)
  have hm : P s = Row26.bound s := D.hm
  rw [hm] at hscore
  obtain ⟨b, hlo, htop, hU, hL, hfill⟩ := ten_side_mid_donor D.hP
    (D.hS.mono fun _ hn => hn.1) D.hl hs ha hb hscore
  rcases le_or_gt a (119 / 2000) with h | h
  · exact hm.not_lt (ten_side_mid_holes D.hP hfill D.hl hs h hlo hU hL hscore)
  have hscale : a ≤ 17 / 282 := by
    unfold Row26.bound at hscore
    norm_num [levU] at hU
    linarith
  exact ten_side_mid_upper D hs h (by linarith) (by linarith [D.hl]) hgrow hscore hlo htop hU hfill

/-- No profile with a middle minimum attains the order-thirteen ramp. -/
theorem ten_side_mid (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 133 / 440 ≤ s) (hu : s < 11 / 36) (ha : 1 / 25 < a) (hb : a < 327 / 5000)
    (hm : P s = (4 * s - 1 / 2) / 13) : False := by
  have H : TenSideSmallData U S P a s := ⟨hP, hS, hl, hu, by linarith, hm⟩
  have hp := ten_side_doubled H (by linarith)
  have D : TenSideMidRamp U S P a s := ⟨hP, hS, hl, hu, ha, hb, hm, hp⟩
  rcases le_or_gt s (7 / 23) with hs | hs
  · rcases le_total a (91 / 1650) with h | h
    · exact ten_side_mid_left D hs h
    rcases le_total a (623 / 10000) with h' | h'
    · exact ten_side_mid_growth_left D hs h h'
    exact ten_side_mid_left_top D hs h'
  rcases le_total a (59 / 1050) with h | h
  · exact ten_side_mid_right D hs h
  rcases le_total a (63 / 1000) with h' | h'
  · have hscore := (ten_side_mid_growth D (by linarith) h' (by linarith)).2
    rcases le_total a (623 / 10000) with h₀ | h₀
    · have hlev := ten_side_mid_growth_right hP (hS.mono fun _ hn => hn.1) hs.le hu.le h h₀
      unfold Row26.bound at hlev
      linarith
    rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - 4 * a) (by linarith)] at hscore
    linarith
  exact ten_side_mid_terminal D hs h'

/-- At 67/220 on multiples of 60060 a middle minimum is impossible. -/
theorem ten_side_mid_switch (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 1 / 25 < a) (hb : a < 327 / 5000) (hm : P (67 / 220) = 3 / 55) : False := by
  have hy := leastPositive_actualPeriod hP (by linarith)
  have hp : WindowPairCap P a := fun _ _ hu hv hbudget =>
    Row3.step_doubled_pair_of_le hP (by linarith) hy (by linarith)
      (hS.mono fun _ hn => hn.1) hm.ge hu hv hbudget
  have D : TenSideMidSwitch U S P a := ⟨hP, hS, ha, hb, hm, hp⟩
  rcases lt_or_ge a (1099 / 20000) with h | h
  · exact ten_side_mid_mesh D h
  rcases lt_or_ge a (24 / 385) with h' | h'
  · exact ten_side_mid_central D h h'
  exact ten_side_mid_late D h' fun _ ht => ten_side_mid_sixfold D hy ha.le ht

end Erdos361.Reciprocal
