module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Exact.TenSideMidTerminalLev
import Erdos361.Exact.TenSideMidTerminalSix
import Erdos361.UpperBound.Rows.Row26.G27TerminalNine
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Excluding equality on the terminal strip of the order-thirteen ramp -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared G27

/-- The ninth powers put the minimum in the sixfold range. There the
translated Lev estimate is strict before the right endpoint. -/
theorem ten_side_mid_terminal {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideMidRamp U S P a s)
    (hs : 7 / 23 < s) (ha : 63 / 1000 ≤ a) : False := by
  have hD := D.hS.mono fun _ h => h.1
  have hp : WindowPairCapUpTo P a s := fun u v hu _ hv _ => D.hp u v hu hv
  have hu := D.hu
  have hb := D.hb
  have hm : P s = Row26.bound s := D.hm
  have hthree := three_windows_le (by linarith) (by linarith) (by linarith) hp
  have hbottom : windowMass P a (s - 3 * a) = P (s - 3 * a) := by
    have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    rw [windowMass, hz (s - 3 * a - a) (by linarith), sub_zero]
  have ha' : 127 / 2000 ≤ a := by
    have hn := terminal4620_ninefold D.hP hD hs.le hu.le
      (max_le (by linarith) (by linarith)) hb.le
    rw [hbottom] at hn
    linarith [D.hm]
  have hn := terminal4620_ninefold_strong D.hP hD hs.le hu.le ha' hb.le
  rw [hbottom] at hn
  have hclip : 36 * Row26.bound s ≤ 31 * a := by linarith
  have hsix := ten_side_mid_terminal_six D hs hclip
  have hstrip := strip_score (ρ := 1 / 6) D.hP (by linarith) (by linarith) (by linarith) hp
    (by linarith)
  exact hm.not_lt (hstrip.trans_lt
    (ten_side_mid_terminal_lev D.hP hD hs.le hu (by linarith) hb.le hclip))

end Erdos361.Reciprocal
