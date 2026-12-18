module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinSmallLowPower
import Erdos361.UpperBound.Rows.T7.LevPrefix
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Six and seven windows near one twenty-fourth -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The prefix left below the projected window is small by the
elementary Lev bound, including the case of a large difference step. -/
private theorem low_short (D : EighthJoinData U S P a) (hl : 1 / 24 ≤ a)
    {t : ℝ} (ht : t ≤ 547 / 10000) : P t ≤ 71 / 25000 := by
  apply (profile_monotone D.hP.toIsProfile ht).trans
  have h420 := D.hS.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn.1
  refine (T7.levPrefix_elementary D.hP h420 (by norm_num)).trans (max_le (by linarith) ?_)
  unfold T7.levBound
  rw [show ⌊(1 : ℝ) / (547 / 10000)⌋₊ = 18 by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num]
  norm_num

/-- If ten copies give an excess, the corresponding labels constrain
every shorter prefix, even when the longest prefix spans two windows. -/
private theorem low_ten (D : EighthJoinData U S P a) (hl : 1 / 24 ≤ a) {t : ℝ}
    (ht : a ≤ t) (hu : t - a ≤ 547 / 10000) (hb : 10 * t ≤ 1 + a)
    (hz : a / 10 + 71 / 25000 < P t) :
    ∀ v : ℝ, a ≤ v → v ≤ t → P v ≤ 2 / 13 * (v - a) := by
  have hwin : a / 10 < windowMass P a t := by
    unfold windowMass
    linarith [low_short D hl hu]
  have hp := eighth_join_low_power D (by linarith) 10 (by decide)
    (D.ha.trans ht) (by simpa using hb) (by simpa using hwin)
  intro v hv hvt
  simpa only [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl, sub_zero]
    using hp a v D.ha hv hvt

/-- Seven full windows or six trimmed windows. At the transition
the projection of the longer remainder also bounds the shorter one. -/
private theorem low_trimmed (D : EighthJoinData U S P a)
    (hl : 1149 / 25000 ≤ a) (hu : a ≤ 8 / 165) (hc : WindowPairCap P a) : False := by
  let t := (1 + 11 * a) / 4 - 6 * a
  have h₆ := eighth_join_low_reverse D hc D.ha 6
    (show (1 + 11 * a) / 4 ≤ 23 / 60 by linarith) (by push_cast; linarith)
  push_cast at h₆
  have hp := low_ten D (by linarith) (show a ≤ t by unfold t; linarith)
    (by unfold t; linarith) (by unfold t; linarith) (by unfold t; linarith)
  have hq := hp t (by unfold t; linarith) le_rfl
  have ha : a ≤ 47 / 1000 := by unfold t at hq; linarith
  have h₇ := eighth_join_low_reverse D hc D.ha 7 le_rfl (by push_cast; linarith)
  push_cast at h₇
  have hr := hp (23 / 60 - 7 * a) (by linarith) (by unfold t; linarith)
  unfold t at hq
  linarith

/-- Seven windows suffice up to the first transition. Beyond it six
full windows leave a prefix controlled by ten or thirteen copies. -/
theorem eighth_join_small_low_seven (D : EighthJoinData U S P a)
    (hl : 1 / 24 ≤ a) (hu : a < 1 / 19) (hc : LongThirdCap U S P) : False := by
  have ha : 0 < a := by linarith
  have hx := hc (leastPositive_actualPeriod D.hP ha)
  rcases le_total a (1149 / 25000) with h | h
  · have hm := eighth_join_low_reverse D hx D.ha 7 le_rfl (by push_cast; linarith)
    push_cast at hm
    have ht : a ≤ 23 / 60 - 7 * a := by linarith
    rcases le_total a (43 / 1000) with h₁ | h₁
    · have hp := low_ten D hl ht (by linarith) (by linarith) (by linarith)
      linarith [hp _ ht le_rfl]
    rcases le_total a (9 / 200) with h₂ | h₂
    · have hp := eighth_join_low_project D ha 10 (by decide) ht
        (by linarith) (by push_cast; linarith)
      push_cast at hp
      rcases le_max_iff.mp hp with hp | hp <;> linarith
    rcases le_total a (1 / 22) with h₃ | h₃
    · have hp := eighth_join_low_project D ha 15 (by decide) ht
        (by linarith) (by push_cast; linarith)
      push_cast at hp
      rcases le_max_iff.mp hp with hp | hp <;> linarith
    have hp := eighth_join_low_project D ha 16 (by decide) ht
      (by linarith) (by push_cast; linarith)
    push_cast at hp
    rcases le_max_iff.mp hp with hp | hp <;> linarith
  rcases le_total a (8 / 165) with h₁ | h₁
  · exact low_trimmed D h h₁ hx
  have hm := eighth_join_low_reverse D hx D.ha 6 le_rfl (by push_cast; linarith)
  push_cast at hm
  have ht : a ≤ 23 / 60 - 6 * a := by linarith
  rcases le_total a (13 / 250) with h₂ | h₂
  · have hp := eighth_join_low_project D ha 10 (by decide) ht
      (by linarith) (by push_cast; linarith)
    push_cast at hp
    rcases le_max_iff.mp hp with hp | hp <;> linarith
  have hp := eighth_join_low_project D ha 13 (by decide) ht
    (by linarith) (by push_cast; linarith)
  push_cast at hp
  rcases le_max_iff.mp hp with hp | hp <;> linarith

end Erdos361.Reciprocal
