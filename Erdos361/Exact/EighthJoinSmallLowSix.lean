module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinSmallLowPower
import all Erdos361.Exact.SevenEndHighEquality
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Five and six reversed windows at the 23/60 switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A period in this range leaves too much mass after five windows
for the tenfold, twelvefold or fourteenfold projection to fit. -/
private theorem eighth_join_six_period (D : EighthJoinData U S P a) {Y : ℝ}
    (hc : WindowPairCap P Y) (ha : 4 / 75 ≤ a) (hy : a ≤ Y)
    (hw : 23 / 20 < 37 * Y / 2 + 2 * a) (hb : a < 14 * (1 / 12 - 5 * Y / 4)) :
    False := by
  have hpre {t : ℝ} (ht : t ≤ 23 / 60) (ht' : 4 * t ≤ 1 + 9 * Y) :
      1 / 12 - (23 / 60 - t) - 5 * Y / 4 ≤ P (t - 5 * Y) := by
    simpa only [Nat.cast_ofNat] using eighth_join_low_reverse D hc (by linarith) 5 ht
      (by push_cast; linarith)
  rcases le_total Y (8 / 135) with h | h
  · have hm := hpre (by linarith : (1 + 9 * Y) / 4 ≤ 23 / 60) (by linarith)
    have hp := eighth_join_low_project (t := (1 + 9 * Y) / 4 - 5 * Y) D (by linarith) 10
      (by decide) (by linarith) (by linarith) (by push_cast; linarith)
    push_cast at hp
    rcases le_max_iff.mp hp with hp | hp <;> linarith
  have hm := hpre (le_refl (23 / 60)) (by linarith)
  have ht : a ≤ 23 / 60 - 5 * Y := by
    by_contra! hlt
    rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ hlt.le] at hm
    linarith
  rcases le_total Y (31 / 500) with h' | h'
  · have hp := eighth_join_low_project D (by linarith) 12 (by decide) ht
      (by linarith) (by push_cast; linarith)
    push_cast at hp
    rcases le_max_iff.mp hp with hp | hp <;> linarith
  have hp := eighth_join_low_project D (by linarith) 14 (by decide) ht
    (by linarith) (by push_cast; linarith)
  push_cast at hp
  rcases le_max_iff.mp hp with hp | hp <;> linarith

/-- Below one eighteenth six windows leave a positive prefix.
Its last member gives another period. Either this period or its
sum with the minimum is excluded. -/
private theorem eighth_join_six_below (D : EighthJoinData U S P a)
    (hl : 1 / 19 ≤ a) (hu : a < 1 / 18) (hc : LongThirdCap U S P) : False := by
  have hx := leastPositive_actualPeriod D.hP (by linarith)
  have hm := eighth_join_low_reverse D (hc hx) D.ha 6 le_rfl (by push_cast; linarith)
  push_cast at hm
  have hp : 0 < P (23 / 60 - 6 * a) := by linarith
  obtain ⟨y, Y, hay, hY, he, hy, _, hev⟩ := exists_prefixTop D.hP (by linarith) hp
  have ha : 4 / 75 ≤ a := by
    by_contra! ha
    rcases le_total a (53 / 1000) with h | h
    · have hq := eighth_join_low_project (t := 23 / 60 - 6 * a) D (by linarith)
        15 (by decide) (by linarith) (by linarith) (by push_cast; linarith)
      push_cast at hq
      rcases le_max_iff.mp hq with hq | hq <;> linarith
    have hq := eighth_join_low_project (t := 23 / 60 - 6 * a) D (by linarith)
      16 (by decide) (by linarith) (by linarith) (by push_cast; linarith)
    push_cast at hq
    rcases le_max_iff.mp hq with hq | hq <;> linarith
  have hy' : IsActualPeriod U S y Y :=
    ⟨hev.mono fun _ hn => (mem_prefixMembers.mp hn.2.1).2, hy, by linarith⟩
  rcases le_or_gt (1 / 9) (a + Y) with h | h
  · exact eighth_join_six_period D (hc hy') ha hay (by linarith) (by linarith)
  have hxy : IsActualPeriod U S (fun n => leastPositive (S n) + y n) (a + Y) := by
    refine ⟨(hx.mem.and hy'.mem).mono fun n hn => (S n).add_mem hn.1 hn.2, ?_, by linarith⟩
    simpa only [Nat.cast_add, add_div] using hx.tendsto.add hy
  have hr := eighth_join_low_reverse D (hc hxy) hxy.pos.le 3 le_rfl (by push_cast; linarith)
  push_cast at hr
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  have hcut : a ≤ 23 / 60 - 3 * (a + Y) := by
    by_contra! hlt
    linarith [hz _ hlt.le]
  linarith [hz a le_rfl, profile_sub_le D.hP.toIsProfile hay,
    profile_sub_le D.hP.toIsProfile hcut]

/-- The period exclusion removes a fixed interval of the retained
prefix. Projecting the two remaining pieces separately rules out
any strict excess above the tenfold cap. -/
private theorem eighth_join_six_ten (D : EighthJoinData U S P a)
    (hl : 1 / 18 ≤ a) (hu : a ≤ 113 / 2000) (hc : LongThirdCap U S P) :
    P ((1 + 9 * a) / 4 - 5 * a) ≤ a / 10 := by
  have hgap : P (1 / 16) ≤ P (113 / 2000) := by
    by_contra! h
    obtain ⟨y, Y, hY, hY', hy⟩ := open_period D.hP (by norm_num) (by norm_num) h
    exact eighth_join_six_period D (hc hy) (by linarith) (by linarith) (by linarith)
      (by linarith)
  by_contra! h
  let t := (1 + 9 * a) / 4 - 5 * a
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  have hex : a / (10 : ℕ) < windowMass P a t := by
    rw [windowMass, hz (t - a) (by unfold t; linarith), sub_zero]
    simpa [t] using h
  have hbound := eighth_join_low_power D (by linarith) 10 (by decide)
    (by unfold t; linarith : 0 ≤ t) (by push_cast; unfold t; linarith) hex
  have h₁ := hbound a (113 / 2000) D.ha hu (by unfold t; linarith)
  have h₂ := hbound (1 / 16) t (by norm_num) (by unfold t; linarith) le_rfl
  unfold t at h₁ h₂
  linarith [hz a le_rfl]

/-- At one eighteenth five windows force equality in the tenfold cap. -/
theorem eighth_join_small_low_equality (D : EighthJoinData U S P (1 / 18))
    (hc : LongThirdCap U S P) : P (7 / 72) = 1 / 180 := by
  have hx := leastPositive_actualPeriod D.hP (by norm_num)
  have hm := eighth_join_low_reverse D (hc hx) D.ha 5
    (by norm_num : (3 : ℝ) / 8 ≤ 23 / 60) (by norm_num)
  have hp := eighth_join_six_ten D le_rfl (by norm_num) hc
  norm_num at hm hp
  exact le_antisymm hp hm

/-- The power comparison for five windows excludes all remaining
scales until the retained prefix no longer reaches the minimum. -/
theorem eighth_join_small_low_six (D : EighthJoinData U S P a)
    (hl : 1 / 19 ≤ a) (hu : a < 1 / 15) (hne : a ≠ 1 / 18)
    (hc : LongThirdCap U S P) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact eighth_join_six_below D hl h hc
  have hx := leastPositive_actualPeriod D.hP (by linarith)
  rcases le_total a (113 / 2000) with h₁ | h₁
  · have hm := eighth_join_low_reverse D (hc hx) D.ha 5
      (by linarith : (1 + 9 * a) / 4 ≤ 23 / 60) (by push_cast; linarith)
    push_cast at hm
    linarith [eighth_join_six_ten D h.le h₁ hc]
  rcases le_total a (157 / 2500) with h₂ | h₂
  · exact eighth_join_six_period D (hc hx) (by linarith) le_rfl (by linarith) (by linarith)
  have hm := eighth_join_low_reverse D (hc hx) D.ha 5 le_rfl (by push_cast; linarith)
  push_cast at hm
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  have ht : a ≤ 23 / 60 - 5 * a := by
    by_contra! hlt
    linarith [hz _ hlt.le]
  rcases le_total a (79 / 1250) with h₃ | h₃
  · have hp := eighth_join_low_project D (by linarith) 15 (by decide) ht
      (by linarith) (by push_cast; linarith)
    push_cast at hp
    rcases le_max_iff.mp hp with hp | hp <;> linarith
  linarith [hz a le_rfl, profile_sub_le D.hP.toIsProfile ht]

end Erdos361.Reciprocal
