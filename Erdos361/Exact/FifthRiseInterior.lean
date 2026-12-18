module

public import Erdos361.Exact.FifthRiseData
import Erdos361.Exact.ZeroAffine
import Erdos361.UpperBound.MiddleInverse
import Erdos361.UpperBound.Rows.Row4.Reduction
import Erdos361.UpperBound.Rows.Row22.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # An interior point of the full terminal interval below two fifths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- The appropriate endpoint bound forces equality at every point
between that endpoint and the cutoff. Choose an interior point close
enough to the endpoint for the window estimates. -/
theorem fifth_rise_data {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hl : 23 / 60 < s) (hu : s < 2 / 5)
    (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, FifthRiseRange s n ∧ 0 < leastPositive (S n))
    (hm : s - 3 / 10 ≤ P s) :
    ∃ r, FifthRiseData U S P a r s := by
  have hd := hS.mono fun _ hn => And.intro hn.1.1 hn.2
  have hcap : ∃ c : ℝ, 23 / 60 ≤ c ∧ c < s ∧ c < 29 / 75 ∧ P c ≤ c - 3 / 10 := by
    by_cases h : 27 / 70 < s
    · have hrow := Row22.holds (27 / 70) (by norm_num) (by norm_num)
      have hb := profileLeOfThreshold (U : Filter ℕ) S P 420 (27 / 70) _
        hP.toIsProfile (by norm_num) ((hd.mono fun _ hn => hn.1).and hP.omits) hrow
      exact ⟨_, by norm_num, h, by norm_num, by norm_num at hb ⊢; exact hb⟩
    have h11 : ∀ᶠ n in U, 4620 ∣ n := by
      filter_upwards [hS] with n hn
      have := hn.1.1
      have := hn.1.2.resolve_left h
      omega
    have hrow := Row4.holds (23 / 60) (by norm_num) (by norm_num)
    have hb := profileLeOfThreshold (U : Filter ℕ) S P 4620 (23 / 60) _
      hP.toIsProfile (by norm_num) (h11.and hP.omits) hrow
    exact ⟨_, le_rfl, hl, by norm_num, by norm_num at hb ⊢; exact hb⟩
  obtain ⟨c, hc, hcs, hcut, hpc⟩ := hcap
  obtain ⟨r, hcr, hr⟩ := exists_between (lt_min hcs hcut)
  obtain ⟨hrs, hru⟩ := lt_min_iff.mp hr
  have hfull (t : ℝ) (hct : c ≤ t) (hts : t ≤ s) : P t = t - 3 / 10 := by
    linarith only [hm, hpc, profile_sub_le hP.toIsProfile hct, profile_sub_le hP.toIsProfile hts]
  have hpos : 0 < a := by
    have ha : 0 ≤ a := le_of_tendsto_of_tendsto tendsto_const_nhds hP.scale
      (Eventually.of_forall fun _ => by positivity)
    rcases ha.eq_or_lt with rfl | h
    · have hline := zero_affine_right (q := 1) (r := -(3 / 10)) hP (hd.mono fun _ hn => hn.2)
        (by linarith) hcs (fun t hct hts => by linarith only [hfull t hct hts])
        (by linarith) (by linarith : s ≤ 1 / 2)
      have h2 := hd.mono fun _ hn => (by decide : 2 ∣ 420).trans hn.1
      have hhalf := profileLeOfThreshold (U : Filter ℕ) S P 2 (1 / 2) _ hP.toIsProfile
        (by norm_num) (h2.and hP.omits) (middleThreshold_two_third (by norm_num) le_rfl)
      linarith
    exact h
  exact ⟨r, hP, hd, hc.trans_lt hcr, hrs, hu, hru, hpos, hfull r hcr.le hrs.le,
    hfull s hcs.le le_rfl, c, hc, hcr, hfull c le_rfl hcs.le⟩

end Erdos361.Reciprocal
