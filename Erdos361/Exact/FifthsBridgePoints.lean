module

public import Erdos361.UpperBound.General.Windows
import all Erdos361.Certificates.Row6Mid.Holes
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two exceptional scales with top window at two fifths -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Moving the top of the reversed windows to the reflection of the cutoff
forces an interval above the minimum. A member there improves the reflection. -/
private theorem fifths_bridge_shift {K j : ℕ} {t : ℝ}
    (hP : StandingProfile U S P a) (hm : P (59 / 140) = 1 / 10)
    (hcap : WindowPairCap P a) (ha : 0 < a) (ht : 2 / 5 < t) (ht' : t ≤ 59 / 140)
    (hj : 1 - ((j : ℝ) + 1) * a = t + 59 / 140)
    (hK : ((K : ℝ) + 1) * a = 2 / 5)
    (hmass : K * a / 4 + ((1 - (j + 1 : ℝ) * a) / 2 - 2 / 5) = 1 / 10)
    (hbud : 4 * t - 1 ≤ (2 * (K : ℝ) - 1) * a) : False := by
  have hx := leastPositive_actualPeriod hP ha
  have hbase := windowBound hP ha.le hcap (2 / 5) K (by linarith) (by linarith) (by linarith)
  have hw := reverseWindows hP.toIsProfile ha.le hcap t K (by linarith) hbud
  rw [sum_windowMass_range] at hw
  have href := reflectedShell_minimum hP ha (j + 1) (s := 59 / 140) (t := t)
    (by linarith) ht'
  push_cast at href
  rw [max_eq_left (by linarith)] at href
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  let r := a + (t - 2 / 5) / 2
  have hr : a < r := by unfold r; linarith
  have hrt : r < t - K * a := by unfold r; linarith
  have hsub := profile_sub_le hP.toIsProfile hr.le
  obtain ⟨z, ζ, hz, hlim, hlo, hhi⟩ := exists_shell_residue hP
    (tendsto_floor_mul_div hP.le_atTop (ha.trans hr).le)
    (tendsto_floor_mul_div hP.le_atTop ((ha.trans hr).trans hrt).le)
    hrt (fun _ => (0 : ZMod 1)) (by norm_num; unfold r at *; linarith)
  have hs := Certificates.Row6Mid.shell_signedTarget hP.toIsProfile hP.omits
    (hz.mono fun _ h => h.1) hx.mem hlim hx.tendsto 1 j
    (show (0 : ℝ) ≤ 2 / 5 by norm_num) (show (2 : ℝ) / 5 ≤ 59 / 140 by norm_num)
  rw [Nat.cast_one, one_mul] at hs
  rcases max_choice ((1 - ζ - j * a) / 2 - 2 / 5) (59 / 140 - (1 - ζ - j * a) / 2)
    with h | h <;> linarith

theorem fifths_bridge_points (hP : StandingProfile U S P a) (hm : P (59 / 140) = 1 / 10)
    (hcap : WindowPairCap P a) (he : a = 2 / 45 ∨ a = 2 / 35) : False := by
  rcases he with rfl | rfl
  · apply fifths_bridge_shift (K := 8) (j := 3) (t := 101 / 252) hP hm hcap <;> norm_num
  · apply fifths_bridge_shift (K := 6) (j := 2) (t := 57 / 140) hP hm hcap <;> norm_num

end Erdos361.Reciprocal
