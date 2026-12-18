module

public import Erdos361.Exact.NinthsData
import Erdos361.Exact.FourLargeDouble
import all Erdos361.Exact.SevenEndMidEquality
import Erdos361.UpperBound.Rows.Row18.Main
import Erdos361.UpperBound.Rows.Row18.TerminalGap
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Large minima at four ninths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The fourfold and mixed bounds can be sharp together only at the
right endpoint, where they fix the mass of the shorter prefix. -/
private theorem ninths_gap (D : NinthsData U S P a) (ha : 1 / 6 ≤ a) (hu : a ≤ 8 / 45) :
    a = 8 / 45 ∧ P (12 / 45) = 2 / 45 := by
  have hP := D.hP
  have hm := D.hm
  have h210 := D.hS.mono fun _ hn => hn.1
  have hp := Row18.four_mul_profile_le (c := 4 / 9 - a) hP
    (h210.mono fun _ h => (by decide : 6 ∣ 210).trans h) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hmix := Row18.mixedTriple_le (t := 4 / 9) hP h210 (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (4 / 9 - a - a)
    (by linarith)
  unfold windowMass at hmix
  rw [hz] at hmix
  rcases max_cases 0 (5 * (4 / 9) - 1 - 7 * a) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h] at hmix
    have he : a = 8 / 45 := by linarith
    refine ⟨he, ?_⟩
    rw [show (12 : ℝ) / 45 = 4 / 9 - a by linarith]
    linarith
  · rw [h] at hmix
    linarith

/-- Two copies of the full interval exclude (11/45,13/45). The prefix
through 11/45 then has a fivefold interval containing the target. -/
private theorem ninths_full_interval (D : NinthsData U S P (8 / 45))
    (hfull : P (17 / 45) - P (16 / 45) = 17 / 45 - 16 / 45) : False := by
  have hP := D.hP
  have hgap := full_reflection hP (by norm_num) (by norm_num) (by norm_num) hfull hfull
  have h₁₂ := (ninths_gap D (by norm_num) le_rfl).2
  have h₁₁ : P (11 / 45) = 2 / 45 := by
    have hlo := profile_monotone hP.toIsProfile (show 11 / 45 ≤ 12 / 45 by norm_num)
    have hhi := profile_monotone hP.toIsProfile (show 12 / 45 ≤ 13 / 45 by norm_num)
    norm_num at hgap hlo hhi h₁₂
    linarith
  have hp : 0 < P (11 / 45) := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, -, hb, -, hspan, -, -, -, -, hfill⟩ :=
    T3.prefixLevBlock_mem hP (by norm_num) hp
  have hdj : d * j ≤ 1 := by
    by_contra! h
    have hprod : (2 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd1 : d = 1 := le_antisymm ((Nat.le_mul_of_pos_right d hj).trans hdj) hd
  have hj1 : j = 1 := le_antisymm ((Nat.le_mul_of_pos_left j hd).trans hdj) hj
  subst d j
  norm_num at hspan
  have hhit := hfill 5 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨n, hn, hmiss⟩ := (hhit.and hP.omits).exists
  exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))

/-- The overlap of the prefix and its double has mass at least 1/18.
Reflection forces equality at scale 8/45 and fills the unpaired interval. -/
private theorem ninths_overlap (D : NinthsData U S P a) (ha : 8 / 45 ≤ a)
    (hd : 3 * P (4 / 9) ≤ P (2 * (4 / 9)) - P (2 * a)) : False := by
  have hP := D.hP
  have hm := D.hm
  have ha₀ : 0 < a := by linarith
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hr := reflectedShell_minimum hP ha₀ 0 ha₀.le (show a ≤ 2 * (4 / 9) by
    by_contra! h
    linarith [profileZeroBelowScale U S P a hP.toIsProfile hP.scale (4 / 9) (by linarith)])
  simp only [Nat.cast_zero, zero_mul, sub_zero] at hr
  have hov : 1 / 18 ≤ P (4 / 9) - P (2 * a) := by
    rcases le_max_iff.mp hr with h | h <;> linarith
  have has : 2 * a < 4 / 9 := by
    by_contra! h
    linarith [profile_monotone hP.toIsProfile h]
  have ht := reflectedShell_minimum hP ha₀ 1 (by linarith) has.le
  simp only [Nat.cast_one, one_mul] at ht
  have he : a = 8 / 45 := by
    rcases le_max_iff.mp ht with h | h <;> linarith
  subst a
  apply ninths_full_interval D
  have htop := reflectedShell_minimum hP ha₀ 1 (by norm_num)
    (show 17 / 45 ≤ 4 / 9 by norm_num)
  have hle := profile_sub_le hP.toIsProfile (show 16 / 45 ≤ 17 / 45 by norm_num)
  norm_num at htop hov
  linarith

/-- Every extremal profile with minimum scale at least one sixth
has zero mass through one third. -/
theorem ninths_high (D : NinthsData U S P a) (ha : 1 / 6 ≤ a) : P (1 / 3) = 0 := by
  have hP := D.hP
  have hm := D.hm
  have hmin : 8 / 45 ≤ a := by
    by_contra! h
    exact h.ne (ninths_gap D ha h.le).1
  have hp : 0 < P (4 / 9) := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbs, hPb, hspan, -, -, hwidth, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem hP (by norm_num) hp
  have hb : b = 4 / 9 := by
    let t := max b (2 / 5)
    have hbt : b ≤ t := le_max_left _ _
    have ht : 2 / 5 ≤ t := le_max_right _ _
    have ht' : t ≤ 4 / 9 := max_le hbs (by norm_num)
    have hcap := (Row18.scaled_all ht ht').profile_le hP D.hS D.ha (hab.trans hbt)
    have hmono := profile_monotone hP.toIsProfile hbt
    have hle : 4 / 9 ≤ t := by linarith
    exact le_antisymm hbs ((le_max_iff.mp hle).resolve_right (by norm_num))
  subst b
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj2 := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j
  · apply profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    by_contra! h
    have hhit := hfill 3 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hn, hmiss⟩ := (hhit.and hP.omits).exists
    exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))
  · norm_num at hspan
    have hdouble := four_large_double (y := y) hP (by norm_num) hp hspan hwidth (by
      filter_upwards [hblock] with n hn
      exact ⟨hn.2.2.2.1, hn.1, hn.2.2.2.2, hn.2.2.1⟩)
    exact (ninths_overlap D hmin hdouble).elim
  · norm_num at hspan
    have hhit := hfill 4 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hn, hmiss, hnS⟩ := (hhit.and (hP.omits.and D.hS)).exists
    exfalso
    apply hmiss
    refine hn n ?_ (by simp) (by simp)
    rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 210).trans hnS.1)]
    rw [(ZMod.natCast_eq_zero_iff 4 2).mpr (by decide), zero_mul]
  · omega

end Erdos361.Reciprocal
