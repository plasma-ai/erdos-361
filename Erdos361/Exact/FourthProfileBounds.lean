module

public import Erdos361.Exact.FourthProfileDefs
import all Erdos361.Exact.FinalSwitchProfile
import Erdos361.UpperBound.General.TypedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Comparing the fourth-band masses with the two interval constructions -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s l b : ℝ} {p : ℕ}

/-- The plateau and the active interval are competitive only on
their respective sides of the prime ramp. -/
theorem FourthCase.mass (h : FourthCase U p l b) (s : ℝ) :
    1 / 30 ≤ fourthProfileMass s p l b ∧ s - 1 / 5 ≤ fourthProfileMass s p l b ∧
    (fourthProfileMass s p l b = 1 / 30 → s ≤ l) ∧
    (fourthProfileMass s p l b = s - 1 / 5 → b ≤ s) := by
  unfold fourthProfileMass
  rcases h with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;>
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> norm_num at * <;> linarith

/-- Neither a full plateau nor the two full bands of order nine permit
any additional mass before one quarter. -/
theorem fourth_join_reflection (hP : StandingProfile U S P a)
    (h : P (1 / 5) - P (1 / 6) = 1 / 30 ∨ P (1 / 9) - P (1 / 10) = 1 / 90) :
    P (1 / 4) ≤ P (7 / 30) := by
  rcases h with h | h
  · obtain ⟨_, _, hy⟩ := period_of_full_interval hP (s := 1 / 6) (t := 1 / 5)
      (by norm_num) (by norm_num) (by linarith)
    have hr := reflectRow hP.toIsProfile hP.omits hy (by decide : 1 ≤ 4) 0
      (bot := 1 / 6) (top := 1 / 5) (b := 7 / 30) (t := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hr
    linarith
  · obtain ⟨_, _, hy⟩ := period_of_full_interval hP (s := 1 / 10) (t := 1 / 9)
      (by norm_num) (by norm_num) (by linarith)
    have hr := reflectRow hP.toIsProfile hP.omits hy (by decide : 1 ≤ 7) 0
      (bot := 1 / 10) (top := 1 / 9) (b := 7 / 30) (t := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hr
    linarith

end Erdos361.Reciprocal
