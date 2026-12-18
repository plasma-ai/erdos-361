module

public import Erdos361.Exact.TenSideMidData
public import Erdos361.UpperBound.Rows.Row26.Basic
import Erdos361.Exact.ThirteenJoinTerminalSix
import Mathlib.Tactic.Linarith

/-! # The terminal sixth-power cap on the order-thirteen rise -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Above `7/23`, equality already gives a strict lower bound of
`33/598` for the profile at `11/36`. -/
theorem ten_side_mid_terminal_six {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideMidRamp U S P a s) (hs : 7 / 23 < s)
    (hband : 36 * Row26.bound s ≤ 31 * a) : windowMass P a (s - 2 * a) ≤ a / 6 := by
  have hm : 33 / 598 < P (11 / 36) := by
    linarith [D.hm, Shared.profile_monotone D.hP.toIsProfile D.hu.le]
  exact thirteen_join_terminal_six D.hP (D.hS.mono fun _ h => h.1) hs.le D.hu.le D.hb.le hm hband

end Erdos361.Reciprocal
