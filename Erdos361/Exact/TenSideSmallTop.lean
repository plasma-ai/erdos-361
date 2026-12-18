module

public import Erdos361.Exact.TenSideSmallData
import Erdos361.Exact.TenSideSmallSeven
import Erdos361.Exact.TenSideSmallTopLev
import all Erdos361.UpperBound.Rows.Row26.LeftShells
import Mathlib.Tactic.Linarith

/-! # Excluding equality at the top of the left rectangles -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Two doubled pairs cover the first four windows. The sevenfold cap
on the next window leaves a prefix with a strict translated Lev score. -/
theorem ten_side_top {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (D : TenSideSmallData U S P a s) (hs : s ≤ 7 / 23)
    (ha : 39 / 1000 ≤ a) (hb : a ≤ 1 / 25) (hp : WindowPairCap P a) : False := by
  have hl := D.hl
  have hcap : WindowPairCapUpTo P a s := fun u v hu _ hv _ => hp u v hu hv
  have h₄ := ten_side_seven_fourth (t := s - 4 * a) D hs (by linarith) hb
    (by linarith) (by linarith) (by linarith)
  have hscore := Row26.five_window_le D.hP hcap (by linarith) (by linarith) D.ha
    (by linarith) h₄
  linarith only [D.hm, hscore, ten_side_top_lev D hs ha hb]

end Erdos361.Reciprocal
