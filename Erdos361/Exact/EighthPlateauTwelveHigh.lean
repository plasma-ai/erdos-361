module

public import Erdos361.Exact.EighthPlateauData
import Erdos361.Exact.EighthPlateauNineteenPower
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A five-slot projection near one tenth -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- The mixed triple leaves more than one sixtieth in the bottom
window. Four copies of that window and one of its successor exceed
the budget. Their common support occupies at most a quarter of the
labels, too few to accommodate the three translates of the bottom. -/
theorem eighth_plateau_twelve_high {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s)
    (hl : 23 / 240 ≤ a) (hu : a < 1 / 10)
    (ht : 2 * windowMass P a s + windowMass P a (s - a) ≤ a) : False := by
  have hs := D.hl
  have hs' := D.hu
  have hy := leastPositive_actualPeriod D.hP D.ha
  have hmono := (windowMassBounds U S P _ a D.hP.toIsProfile hy).1
    (show s - a ≤ s by linarith)
  have hm : windowMass P a s + windowMass P a (s - a) +
      windowMass P a (s - 2 * a) = 1 / 12 := by
    unfold windowMass
    rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (s - 2 * a - a)
      (by linarith), show s - a - a = s - 2 * a by ring]
    linarith [D.hm]
  have hw : 1 / 60 < windowMass P a (s - 2 * a) := by linarith
  let t : Fin 5 → ℝ := ![s - 2 * a, s - 2 * a, s - 2 * a, s - 2 * a, s - a]
  obtain ⟨T, -, hT, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 5 t
    D.hP.toIsProfile hy (tendsto_natCast_div_self D.hP.le_atTop) (by linarith)
    (fun i => by fin_cases i <;> simp [t] <;> linarith)
    (by simp [t, Fin.sum_univ_five]; linarith)
  have hsur : a < ∑ i, windowMass P a (t i) := by
    simp [t, Fin.sum_univ_five]
    linarith
  obtain ⟨e, b, A, he, -, hev, -, -, -, hrank, hsub, -⟩ :=
    surplusWord D.hP (D.hS.mono fun _ hn => hn.1) hy (by decide : 2 ≤ 5) hT hbudget
      (fun i j h => Eventually.of_forall (hnest i j h)) hsur
  have hmin (i : Fin 5) : (A 0).card ≤ (A i).card :=
    Finset.card_le_card (hsub 0 i (by fin_cases i <;> simp [t]; linarith))
  have hcard : 4 * ((A 0).card : ℝ) ≤ e := by
    rw [Fin.sum_univ_five] at hrank
    have h₁ := hmin 1
    have h₂ := hmin 2
    have h₃ := hmin 3
    have h₄ := hmin 4
    exact_mod_cast (show 4 * (A 0).card ≤ e by omega)
  let _ : NeZero e := ⟨by omega⟩
  have hmass := eighth_plateau_nineteen_rank (t := s - 2 * a) (C := A 0) D (hT 0)
    (hev.mono fun _ hn => ⟨hn.1, hn.2.2 0⟩) 2 (by linarith) (by push_cast; linarith)
  push_cast at hmass
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  linarith [mul_lt_mul_of_pos_left hw he', mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ s by linarith), mul_lt_mul_of_pos_left hs' he']

end Erdos361.Reciprocal
