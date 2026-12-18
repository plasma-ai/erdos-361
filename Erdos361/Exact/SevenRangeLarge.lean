module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Anchors.A10.P8Power
import Erdos361.UpperBound.General.Windows
import all Erdos361.UpperBound.Rows.Row16.LargeCorridorDonors
import Erdos361.UpperBound.Rows.Row16.Main
import all Erdos361.UpperBound.Rows.Row16.R40Large
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Large minima on the order-seven ramp around three tenths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At the upper end of the step-one, parameter-two case, the cutoff
for four copies lies within one period of the minimum. Its projection
bound leaves too little room to attain the ramp at the full cutoff. -/
private theorem seven_range_fourfold (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hu : s ≤ 256 / 825) (hm : (2 * s - 1 / 6) / 7 ≤ P s)
    (ha : (6 - 16 * s) / 7 ≤ a) (hw : 2 * P s ≤ s - a) : False := by
  let t := (1 + a) / 4
  have ht : 4 * t = 1 + a := by unfold t; linarith
  have hat : a ≤ t := by linarith
  have hts : t ≤ s := by linarith
  have hwindow := A10.projectedPower_window (t := t) hP hS (by linarith) (by linarith)
    (by decide) (by norm_num; linarith) Row16.fourfoldRankCap
  rw [windowMass, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale (t - a)
    (by linarith), sub_zero, max_eq_right (sub_nonneg.mpr hat)] at hwindow
  have htail := Shared.profile_sub_le hP.toIsProfile hts
  rcases le_max_iff.mp hwindow with h | h
  · have hphase := h.trans (min_le_left _ _)
    norm_num at hphase
    linarith
  · linarith [min_le_right a (t - a)]

/-- Attaining the ramp forces a least scale strictly below twice its mass. -/
theorem seven_range_large (hP : StandingProfile U S P a)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (hd : ∀ᶠ n in U, 60 ∣ n)
    (hl : 8 / 27 ≤ s) (hu : s ≤ 256 / 825) (hm : (2 * s - 1 / 6) / 7 ≤ P s) :
    a < 2 * ((2 * s - 1 / 6) / 7) := by
  by_contra! ha
  have hp : 0 < P s := by linarith
  obtain ⟨D, hw⟩ := A10.exists_prefixDonor_with_span hP (by linarith) hp
  have hb : D.b = s := by
    let t := max D.b (31 / 120)
    have hbt : D.b ≤ t := le_max_left _ _
    have ht : 31 / 120 ≤ t := le_max_right _ _
    have ht' : t ≤ 19 / 60 := max_le (by linarith [D.b_le]) (by norm_num)
    have hcap := (Row16.scaled_all ht ht').profile_le hP (hd.and hx) (by linarith)
      (D.b_ge.trans hbt)
    have hmass := Shared.profile_monotone hP.toIsProfile hbt
    have hle : s ≤ t := by linarith [D.mass_eq]
    exact le_antisymm D.b_le ((le_max_iff.mp hle).resolve_right (by linarith))
  have hspan := D.span
  have hdk : D.d * D.k ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ D.d * (D.k : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hdiv (h : D.d ∣ 60) : ∀ᶠ n in U, D.d ∣ n := hd.mono fun _ hn => h.trans hn
  rcases Row16.small_donor_type D.d_pos D.k_pos hdk with ⟨hd', hk⟩ | ⟨hd', hk⟩ | ⟨hd', hk⟩
  · apply D.no_straddle_of_dvd hP (h := 4) (by simp [hk]) (by simp [hd']) (hdiv (by simp [hd']))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk] at hspan ⊢
    constructor <;> linarith
  · apply D.no_straddle_of_dvd hP (h := 4) (by simp [hk]) (by simp [hd']) (hdiv (by simp [hd']))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk] at hspan hw ⊢
    constructor <;> linarith
  · rcases lt_or_ge a ((6 - 16 * s) / 7) with h | h
    · apply D.no_straddle_of_dvd hP (h := 5) (by simp [hk]) (by simp [hd']) (hdiv (by simp [hd']))
      norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk]
      constructor <;> linarith
    · norm_num [hd', hk] at hspan
      exact seven_range_fourfold hP (hd.and hx) hu hm h (by linarith)

end Erdos361.Reciprocal
