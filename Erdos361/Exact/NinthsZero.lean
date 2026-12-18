module

public import Erdos361.Exact.NinthsData
import Erdos361.Exact.RampShapeShift
import all Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.Row15.Main
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Zero minimum scale at four ninths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}

/-- Eight equal windows leave a prefix of length one forty-eighth.
Pairing them in reverse bounds the average density outside the prefix
by one quarter. Twelve translates of the prefix reach one quarter. -/
theorem ninths_zero (D : NinthsData U S P 0) (hc : NinthsCap U S P) :
    1 / 16 ≤ P (1 / 4) ∧ (∀ᶠ n in U, ¬ 4 ∣ n) := by
  have hx := D.hS.mono fun _ h => h.2
  let b : ℝ := 61 / 1152
  obtain ⟨y, hy⟩ := T7.exists_period_of_zero D.hP hx (r := b) (by unfold b; norm_num)
  have hpos (i : ℕ) (hi : i ≤ 8) : 0 ≤ 4 / 9 - i * b := by
    have h : (i : ℝ) ≤ 8 := by exact_mod_cast hi
    unfold b
    linarith
  have hpair (i : ℕ) (hi : i < 8) :
      windowMass P b (4 / 9 - i * b) +
        windowMass P b (4 / 9 - ((8 - 1 - i : ℕ) : ℝ) * b) ≤ b / 2 := by
    apply hc hy _ _ (hpos _ hi.le) (hpos _ (by omega)) <;>
      rw [T3.reversePair_sum hi] <;> unfold b <;> norm_num
  have hrev := Finset.sum_range_reflect (fun i : ℕ => windowMass P b (4 / 9 - i * b)) 8
  have hle := Finset.sum_le_sum fun i hi => hpair i (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib, hrev, sum_windowMass_range, D.hm,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have hfirst : 1 / 192 ≤ P (1 / 48) := by
    rw [show 4 / 9 - (↑(8 : ℕ) : ℝ) * b = 1 / 48 by unfold b; norm_num] at hle
    unfold b at hle
    norm_num at hle
    linarith
  have hmass (k : ℕ) : (k : ℝ) / 192 ≤ P (k / 48) := by
    induction k with
    | zero =>
      norm_num [profileZeroBelowScale U S P 0 D.hP.toIsProfile D.hP.scale 0 le_rfl]
    | succ k ih =>
      have h := ramp_shift D.hP hx le_rfl (show (0 : ℝ) ≤ k / 48 by positivity)
        (show (0 : ℝ) ≤ 1 / 48 by norm_num)
      rw [zero_add, profileZeroBelowScale U S P 0 D.hP.toIsProfile D.hP.scale 0 le_rfl] at h
      rw [Nat.cast_succ, add_div (k : ℝ) 1 48]
      linarith
  have hq : 1 / 16 ≤ P (1 / 4) := by
    convert hmass 12 using 1 <;> norm_num
  refine ⟨hq, Ultrafilter.eventually_not.mpr ?_⟩
  intro h4
  have h60 : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n) := by
    filter_upwards [D.hS, h4] with n hn h
    exact ⟨by omega, hn.2⟩
  have hcap := (Row15.scaled_all (by norm_num) le_rfl).profile_le D.hP h60 le_rfl (by norm_num)
  linarith [profile_sub_le D.hP.toIsProfile (by norm_num : (37 : ℝ) / 150 ≤ 1 / 4)]

end Erdos361.Reciprocal
