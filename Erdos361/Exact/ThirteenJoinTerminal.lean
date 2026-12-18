module

public import Erdos361.Exact.ThirteenJoinData
import Erdos361.Exact.ThirteenJoinTerminalLev
import Erdos361.Exact.ThirteenJoinTerminalSix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The terminal scales at eleven thirty-sixths

The ninth powers force a minimum of at least 2/31. The sixfold
cap then leaves a short prefix of mass at least a/12. Doubling
that prefix improves the first window by more than the remaining
slack, including at the translated Lev equality.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared G27

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem terminal_nine (D : ThirteenJoinData U S P a) (ha : 631 / 10000 ≤ a)
    (hp : WindowPairCapUpTo P a (11 / 36)) :
    2 / 31 ≤ a ∧ P (11 / 36 - 3 * a) ≤ a / 9 := by
  have hthree := three_windows_le D.ha.le (by linarith [D.hb]) (by linarith) hp
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  have hbottom : windowMass P a (11 / 36 - 3 * a) = P (11 / 36 - 3 * a) := by
    rw [windowMass, hz (11 / 36 - 3 * a - a) (by linarith), sub_zero]
  have h₀ : (7 : ℝ) / 23 ≤ 11 / 36 := by norm_num
  have h₁ : 127 / 2000 ≤ a := by
    have hn := terminal4620_ninefold D.hP D.hD h₀ le_rfl
      (max_le (by linarith) (by linarith)) D.hb
    rw [hbottom] at hn
    linarith only [D.hm, hthree, hn]
  have hn := terminal4620_ninefold_strong D.hP D.hD h₀ le_rfl h₁ D.hb
  rw [hbottom] at hn
  exact ⟨by linarith only [D.hm, hthree, hn], hn⟩

theorem thirteen_join_terminal (D : ThirteenJoinData U S P a) (ha : 631 / 10000 ≤ a)
    (hp : WindowPairCapUpTo P a (11 / 36)) : False := by
  obtain ⟨ha', hnine⟩ := terminal_nine D ha hp
  have hb := D.hb
  have hsix := thirteen_join_terminal_six D.hP D.hD (by norm_num) le_rfl hb D.hR'
    (by unfold Row26.bound; linarith)
  have hstrip := strip_score (ρ := 1 / 6) D.hP D.ha (by linarith) (by linarith) hp
    (by linarith)
  let v := 1 / 2 - 11 / 36 - 3 * a / 2
  have hv : v = 7 / 36 - 3 * a / 2 := by unfold v; linarith
  have hv' : a / 12 ≤ P v := by unfold v; linarith only [D.hm, hstrip]
  have hdouble := thirteen_join_terminal_double D.hP D.hD ha' hb hv hv'
  have htrim : P (2 * v - a) - P (2 * a) ≤ a / 36 := by
    rcases le_total (2 * v - a) (2 * a) with h | h
    · linarith only [profile_monotone D.hP.toIsProfile h, D.ha]
    · linarith only [profile_sub_le D.hP.toIsProfile h, hv, ha']
  have h₀ := hp (11 / 36) (2 * v) (by norm_num) le_rfl (by linarith) (by linarith)
    (by linarith)
  have h₁ := hp (11 / 36 - a) (11 / 36 - a) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  unfold windowMass at h₀ h₁ hsix
  rw [show 11 / 36 - a - a = 11 / 36 - 2 * a by linarith] at h₁
  rw [show 11 / 36 - 2 * a - a = 11 / 36 - 3 * a by linarith] at hsix
  linarith only [D.hm, hv', hdouble, htrim, h₀, h₁, hsix, hnine, hb]

end Erdos361.Reciprocal
