module

public import Erdos361.UpperBound.Rows.Row26.LeftHighSix
import Erdos361.Certificates.Row26Left.TerminalLeft
import Erdos361.Certificates.Row26Left.Transition
import Erdos361.UpperBound.Rows.Row26.Gate
import Erdos361.UpperBound.Rows.Row26.LeftTransitionNine
import Erdos361.UpperBound.Rows.Row26.LeftTransitionSix
import Erdos361.UpperBound.Rows.T5b.Lev
import Erdos361.UpperBound.Rows.T5b.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Row 26: the upper left strips

From `623/10000`, the terminal comparison uses either the ninefold cap on the last window or
the shifted strip with an upper bound on the third window. The shifted strip leaves a physical
prefix through `1/2 - s - 3a/2`. Its translated Lev alternatives are checked on either side of
`8/125`.
-/

@[expose] public section

open Filter

namespace Erdos361.Row26

open Shared Certificates Certificates.LevBranches

private theorem left_strip {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s ρ : ℝ} (hP : StandingProfile U S P a) (hcap : WindowPairCapUpTo P a s)
    (hl : 133 / 440 ≤ s) (hr : s ≤ 7 / 23) (ha : 623 / 10000 ≤ a) (ha' : a ≤ 327 / 5000)
    (hsix : windowMass P a (s - 2 * a) ≤ ρ * a) :
    P s ≤ s - 1 / 4 - (1 / 4 - ρ) * a + P (1 / 2 - s - 3 * a / 2) :=
  T5b.shortPrefix_bound hP (by linarith) (by linarith) (by linarith)
    (hcap s ((1 + a) / 2 - s) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)) hsix

/-- The upper transition splits along the sixfold budget line. -/
theorem transition_left {s : ℝ} (hl : 133 / 440 ≤ s) (hr : s ≤ 7 / 23) :
    ScaledPrefixBound 4620 s (bound s) (623 / 10000) (8 / 125) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass ha₀ ha ha' hex => ?_
  have hd := hclass.mono fun _ h => h.1
  have hcap := movingDoubled hP hd (by linarith) hl hr hex
  rcases le_total (13 * a) (6 * s - 1) with h9 | h6
  · have hthree := reverseWindowsUpTo hP.toIsProfile ha₀ (by linarith) hcap s 3 le_rfl
      (by linarith) (by norm_num; linarith)
    rw [sum_windowMass_range] at hthree
    norm_num at hthree
    have hlast := leftTransitionNine hP hd hl hr ha ha' hex
    unfold windowMass at hlast
    rw [show s - 3 * a - a = s - 4 * a by ring,
      profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - 4 * a) (by linarith)] at hlast
    unfold bound at hex
    linarith
  · have hstrip := left_strip hP hcap hl hr ha (by linarith)
      (leftTransitionSix hP hd hl hr ha ha' h6 hex)
    have hlev := T5b.levScore (s := s) transition_extra transition_steps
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
    unfold bound at hex
    linarith

/-- The last strip left of `7/23`, up to the range of anchor A1. -/
theorem terminal_left {s : ℝ} (hl : 133 / 440 ≤ s) (hr : s ≤ 7 / 23) :
    ScaledPrefixBound 4620 s (bound s) (8 / 125) (327 / 5000) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha ha' hex => ?_
  have hd := hclass.mono fun _ h => h.1
  have hcap := movingDoubled hP hd (by linarith) hl hr hex
  have hstrip := left_strip hP hcap hl hr (by linarith) ha' (leftHighSix hP hd hl hr ha ha' hex)
  have hlev := T5b.levScore (s := s) terminalLeft_extra terminalLeft_steps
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
  unfold bound at hex
  linarith

end Erdos361.Row26
