module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.ElevenExtendWord
import all Erdos361.Exact.SevenEndMidEquality
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Active intervals at minimum scale one tenth

Use units of 1/1440. Adding a member of one active interval to
another preserves positive mass, as does adding the minimum.
The reflections of the dense terminal interval and its double
therefore forbid explicit combinations of active intervals.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}

/-- The projection with two terminal slots leaves at least 24 units
of mass between the minimum and the end of the first window. -/
theorem eighth_tenth_mass (D : EighthJoinData U S P (1 / 10))
    (hd : P (23 / 60) - P (3 / 8) = 1 / 120) : 1 / 60 ≤ P (11 / 60) := by
  have hx := leastPositive_actualPeriod D.hP (by norm_num)
  have hw := eleven_projection_word D.hP (D.hS.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn.1)
    hx (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num : (3 : ℝ) / 8 < 23 / 60)
    (by linarith) (by decide : 2 ≤ 3) ![23 / 60, 23 / 60, 17 / 60] 0 rfl
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_succ])
  have hm := (windowMassBounds U S P _ _ D.hP.toIsProfile hx).1
    (by norm_num : (17 : ℝ) / 60 ≤ 23 / 60)
  norm_num [Fin.sum_univ_succ, windowMass] at hw hm
  linarith only [D.hm, hw, hm]

/-- Position and cumulative mass in units of 1/1440. -/
noncomputable def eighthTenthProfile (P : ℝ → ℝ) (i : ℕ) : ℝ :=
  1440 * P (i / 1440)

private theorem eighth_tenth_shift (D : EighthJoinData U S P (1 / 10))
    {i j p q : ℕ} {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y)
    (hp : p / (1440 : ℝ) ≤ Y) (hq : Y ≤ q / (1440 : ℝ))
    (h : eighthTenthProfile P i < eighthTenthProfile P j) :
    eighthTenthProfile P (i + p) < eighthTenthProfile P (j + q) := by
  unfold eighthTenthProfile at *
  have hij : i / (1440 : ℝ) ≤ j / (1440 : ℝ) := by
    by_contra! h'
    linarith [profile_monotone D.hP.toIsProfile h'.le]
  have hw := (windowMassBounds U S P _ _ D.hP.toIsProfile hy).1 (add_le_add_left hij Y)
  simp only [windowMass, add_sub_cancel_right] at hw
  push_cast
  have hl := profile_monotone D.hP.toIsProfile
    (show ((i : ℝ) + p) / 1440 ≤ i / 1440 + Y by linarith)
  have hu := profile_monotone D.hP.toIsProfile
    (show j / 1440 + Y ≤ ((j : ℝ) + q) / 1440 by linarith)
  linarith only [hl, hu, hw, h]

private theorem eighth_tenth_add (D : EighthJoinData U S P (1 / 10))
    {i j p q : ℕ} (hp : 0 < p) (hh : eighthTenthProfile P p < eighthTenthProfile P q)
    (k : ℕ) (h : eighthTenthProfile P i < eighthTenthProfile P j) :
    eighthTenthProfile P (i + k * p) < eighthTenthProfile P (j + k * q) := by
  unfold eighthTenthProfile at hh
  have hp' : 0 < p / (1440 : ℝ) := by positivity
  have hpq : p / (1440 : ℝ) ≤ q / (1440 : ℝ) := by
    by_contra! h'
    linarith [profile_monotone D.hP.toIsProfile h'.le]
  obtain ⟨y, Y, hlo, hhi, hmem, hlim⟩ := T3.exists_member_of_lt D.hP hp'.le hpq (by linarith)
  have hy : IsActualPeriod U S y Y := ⟨hmem, hlim, hp'.trans_le hlo⟩
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simpa only [Nat.succ_mul, ← add_assoc] using eighth_tenth_shift D hy hlo hhi ih

/-- A positive combination of active intervals cannot fit either gap,
even after translating by copies of the minimum. -/
theorem eighth_tenth_exclude (D : EighthJoinData U S P (1 / 10))
    (hd : P (23 / 60) - P (3 / 8) = 1 / 120)
    (i w j z h l k : ℕ)
    (hc : 0 < i ∧ 0 < j ∧
      let L := i + h * i + l * j + k * 144
      let R := i + w + h * (i + w) + l * (j + z) + k * 144
      (888 ≤ L ∧ R ≤ 900) ∨ (336 ≤ L ∧ R ≤ 360)) :
    eighthTenthProfile P (i + w) - eighthTenthProfile P i ≤ 0 ∨
    eighthTenthProfile P (j + z) - eighthTenthProfile P j ≤ 0 := by
  by_contra! hbad
  have hi := sub_pos.mp hbad.1
  have hj := sub_pos.mp hbad.2
  have hsum := eighth_tenth_add D hc.2.1 hj l (eighth_tenth_add D hc.1 hi h hi)
  have hmove (k : ℕ) :
      eighthTenthProfile P (i + h * i + l * j + k * 144) <
      eighthTenthProfile P (i + w + h * (i + w) + l * (j + z) + k * 144) := by
    induction k with
    | zero => simpa using hsum
    | succ k ih =>
      rw [Nat.succ_mul, ← add_assoc, ← add_assoc]
      exact eighth_tenth_shift D (leastPositive_actualPeriod D.hP (by norm_num))
        (by norm_num) (by norm_num) ih
  have hmono : Monotone (eighthTenthProfile P) := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left (profile_monotone D.hP.toIsProfile
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) (by norm_num))) (by norm_num)
  rcases hc.2.2 with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · have hg := (hmono hl).trans_lt ((hmove k).trans_le (hmono hu))
    obtain ⟨homit, hlim⟩ := omittedPeriodMultiple D.hP (leastPositive_actualPeriod D.hP (by norm_num)) 0
    have hp := pairCountOmittedLimit D.hP.toIsProfile homit (c := 1 / 2)
      (by norm_num at hlim ⊢; exact hlim) (by norm_num : (0 : ℝ) ≤ 3 / 8)
      (by norm_num : (3 : ℝ) / 8 ≤ 23 / 60)
    norm_num [eighthTenthProfile] at hg hp
    linarith
  · have hg := (hmono hl).trans_lt ((hmove k).trans_le (hmono hu))
    have hfull : P (23 / 60) - P (3 / 8) = 23 / 60 - 3 / 8 := by linarith
    have hp := full_reflection D.hP (by norm_num) (by norm_num) (by norm_num) hfull hfull
    norm_num [eighthTenthProfile] at hg hp
    linarith

end Erdos361.Reciprocal
