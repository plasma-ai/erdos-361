module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Exact.TenSideMidLeftChecks
import Erdos361.Exact.TenSideMidSix
import Erdos361.Exact.TenSideMidSixHigh
import Erdos361.Exact.TenSideMidSixNine
import all Erdos361.UpperBound.Rows.Row26.LeftTerminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Terminal strips from 133/440 to 7/23 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Certificates Certificates.LevBranches

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ}

private theorem ten_side_mid_left_transition (D : TenSideMidRamp U S P a s)
    (hr : s ≤ 7 / 23) (ha : 623 / 10000 ≤ a) (ha' : a ≤ 8 / 125) : False := by
  have hl := D.hl
  have hP := D.hP
  have hd := D.hS.mono fun _ h => h.1
  have hex := D.hm
  have ha₀ : 0 ≤ a := by linarith
  have hcap : WindowPairCapUpTo P a s := fun u v hu _ hv _ => D.hp u v hu hv
  rcases le_total (13 * a) (6 * s - 1) with h9 | h6
  · have hthree := reverseWindowsUpTo hP.toIsProfile ha₀ (by linarith) hcap s 3 le_rfl
      (by linarith) (by norm_num; linarith)
    rw [sum_windowMass_range] at hthree
    norm_num at hthree
    have hlast := ten_side_mid_nine D hr ha ha'
    unfold windowMass at hlast
    rw [show s - 3 * a - a = s - 4 * a by ring,
      profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - 4 * a) (by linarith)] at hlast
    linarith
  · have hstrip := Row26.left_strip hP hcap hl hr ha (by linarith)
      (ten_side_mid_six D hr ha ha' h6)
    have hlev := T5b.levScoreStrict (s := s)
      ten_side_mid_transition_checks.1 ten_side_mid_transition_checks.2
      (by norm_num [transition, NQ.val_ofFrac]) rfl hP hd
      (by norm_num [transition, NQ.val_ofFrac]; linarith)
      (by norm_num [transition, NQ.val_ofFrac]; linarith)
      (by norm_num [transition, NQ.val_ofFrac]; linarith)
      (by norm_num [transition, NQ.val_ofFrac]; linarith)
      (by
        intro r hr b p
        simp only [transition, List.mem_singleton] at hr
        subst r
        rw [row_holds]
        norm_num [SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac, val_nat]
        linarith)
      (by norm_num [transition, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
      (by simp [transition])
    have hcut : transition.top s a = 1 / 2 - s - 3 * a / 2 := by
      norm_num [transition, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      ring
    rw [hcut] at hlev
    norm_num [transition, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at hlev
    linarith

private theorem ten_side_mid_left_terminal (D : TenSideMidRamp U S P a s)
    (hr : s ≤ 7 / 23) (ha : 8 / 125 ≤ a) (ha' : a ≤ 327 / 5000) : False := by
  have hl := D.hl
  have hP := D.hP
  have hd := D.hS.mono fun _ h => h.1
  have hex := D.hm
  have hcap : WindowPairCapUpTo P a s := fun u v hu _ hv _ => D.hp u v hu hv
  have hstrip := Row26.left_strip hP hcap hl hr (by linarith) ha' (ten_side_mid_high_six D hr ha)
  have hlev := T5b.levScoreStrict (s := s)
    ten_side_mid_terminalLeft_checks.1 ten_side_mid_terminalLeft_checks.2
    (by norm_num [terminalLeft, NQ.val_ofFrac]) rfl hP hd
    (by norm_num [terminalLeft, NQ.val_ofFrac]; linarith)
    (by norm_num [terminalLeft, NQ.val_ofFrac]; linarith)
    (by norm_num [terminalLeft, NQ.val_ofFrac]; linarith)
    (by norm_num [terminalLeft, NQ.val_ofFrac]; linarith)
    (by simp [terminalLeft])
    (by norm_num [terminalLeft, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
    (by simp [terminalLeft])
  have hcut : terminalLeft.top s a = 1 / 2 - s - 3 * a / 2 := by
    norm_num [terminalLeft, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
    ring
  rw [hcut] at hlev
  norm_num [terminalLeft, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at hlev
  linarith

/-- The two terminal strips on the left of seven twenty-thirds. -/
theorem ten_side_mid_left_top (D : TenSideMidRamp U S P a s)
    (hr : s ≤ 7 / 23) (ha : 623 / 10000 ≤ a) : False := by
  rcases le_total a (8 / 125) with h | h
  · exact ten_side_mid_left_transition D hr ha h
  exact ten_side_mid_left_terminal D hr h D.hb.le

end Erdos361.Reciprocal
