module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinSmallLowPower
import Erdos361.Exact.ElevenExtendWord
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The one-eighteenth endpoint at the switch to the order-five rise -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

/-- A sharp five-window bound forces the final interval to be full.
The words with indices 011 and 0234 then leave too much mass in
the sixth window for its ninefold projection. -/
theorem eighth_join_low_edge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (D : EighthJoinData U S P (1 / 18)) (hc : LongThirdCap U S P)
    (he : P (7 / 72) = 1 / 180) : False := by
  let a : ℝ := 1 / 18
  let s : ℝ := 23 / 60
  have ha : 0 < a := by norm_num [a]
  have hx := leastPositive_actualPeriod D.hP ha
  have h420 := D.hS.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn.1
  have hfull : P s - P (3 / 8) = s - 3 / 8 := by
    have h := reverseWindows D.hP.toIsProfile ha.le (hc hx) (3 / 8) 5
      (by norm_num [a]) (by norm_num [a])
    rw [sum_windowMass_range, show 3 / 8 - (5 : ℕ) * a = 7 / 72 by norm_num [a], he] at h
    norm_num [a] at h
    unfold s
    linarith [D.hm, profile_sub_le D.hP.toIsProfile (by norm_num : (3 : ℝ) / 8 ≤ 23 / 60)]
  have h₃ := eleven_projection_word D.hP h420 hx (by norm_num) (by norm_num [s]) hfull
    (by decide : 2 ≤ 3) ![s, s - a, s - a] 0 rfl
    (by intro i; fin_cases i <;> norm_num [a, s]) (by norm_num [Fin.sum_univ_three, a, s])
  have h₄ := eleven_projection_word D.hP h420 hx (by norm_num) (by norm_num [s]) hfull
    (by decide : 2 ≤ 4) ![s, s - 2 * a, s - 3 * a, s - 4 * a] 0 rfl
    (by intro i; fin_cases i <;> norm_num [a, s]) (by norm_num [Fin.sum_univ_four, a, s])
  simp [Fin.sum_univ_three] at h₃
  simp [Fin.sum_univ_four] at h₄
  rw [show (18 : ℝ)⁻¹ = a by simp [a]] at h₃ h₄
  have hmono := (windowMassBounds U S P _ a D.hP.toIsProfile hx).1
    (show s - a ≤ s by linarith)
  have h₅ := eighth_join_low_project D ha 9 (by decide) (show a ≤ s - 5 * a by norm_num [a, s])
    (by norm_num [a, s]) (by norm_num [a, s])
  norm_num [a, s, max_def] at h₅
  have htel : windowMass P a s + windowMass P a (s - a) +
      windowMass P a (s - 2 * a) + windowMass P a (s - 3 * a) +
      windowMass P a (s - 4 * a) + P (s - 5 * a) = 1 / 12 := by
    unfold windowMass
    rw [show s - a - a = s - 2 * a by ring, show s - 2 * a - a = s - 3 * a by ring,
      show s - 3 * a - a = s - 4 * a by ring, show s - 4 * a - a = s - 5 * a by ring]
    linarith [show P s = 1 / 12 from D.hm]
  rw [show s - 5 * a = 19 / 180 by norm_num [s, a]] at htel
  unfold a at h₃ h₄ hmono htel
  linarith only [h₃, h₄, hmono, h₅, htel]

end Erdos361.Reciprocal
