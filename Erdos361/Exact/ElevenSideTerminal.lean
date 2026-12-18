module

public import Erdos361.Exact.ElevenSideData
import Erdos361.Exact.ElevenSideTerminalLev
import Erdos361.Exact.ElevenSideTerminalSix
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Excluding the terminal scales at equality above seven twenty-thirds -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared G27

/-- At the sixfold budget the strip has a strictly smaller translated
Lev score. Below this budget three windows and the trimmed ninth
power are already strictly below the moving bound. -/
theorem eleven_side_terminal {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : ElevenSideData U S P a s)
    (hs : 7 / 23 < s) (ha : 63 / 1000 ≤ a) (hp : WindowPairCapUpTo P a s) : False := by
  have hu := D.hu
  have hb := D.hb
  rcases le_total (6 * s - 1) (13 * a) with hclip | hclip
  · have hsix := eleven_side_terminal_six D.hP D.hD hs ha hb (D.hR' hs) hclip
    have h := strip_score D.hP D.ha (by linarith) (by linarith) hp hsix
    exact D.hm.not_lt (h.trans_lt (eleven_side_terminal_lev D.hP D.hD hs.le hu ha hb hclip))
  have hthree := three_windows_le D.ha.le (by linarith) (by linarith) hp
  have hnine := terminal420_ninefold D.hP D.hD hs.le hu ha hb
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  have hbottom : windowMass P a (s - 3 * a) = P (s - 3 * a) := by
    rw [windowMass, hz (s - 3 * a - a) (by linarith), sub_zero]
  obtain ⟨-, htrim, -⟩ := windowMassBounds U S P _ a D.hP.toIsProfile
    (leastPositive_actualPeriod D.hP D.ha)
  have htail := htrim _ _ (min_le_left (s - 3 * a) ((1 + a) / 9))
  rw [hbottom] at htail
  have hm := D.hm
  unfold Row21.bound at hm
  rcases le_total (s - 3 * a) ((1 + a) / 9) with h | h
  · rw [min_eq_left h] at htail hnine
    linarith
  · rw [min_eq_right h] at htail hnine
    linarith

end Erdos361.Reciprocal
