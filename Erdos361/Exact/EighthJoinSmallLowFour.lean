module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinSmallLowPower
import all Erdos361.Exact.SevenEndHighEquality
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Four windows at the switch to the order-five rise -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Pair two strings of four windows in opposite orders, reflecting
the upper shell in the target minus four minimum periods. -/
private theorem join_four_reflect (D : EighthJoinData U S P a)
    (hl : 1 / 15 ≤ a) (hu : a ≤ 69 / 1000) (hc : WindowPairCap P a) :
    17 / 60 - 4 * a ≤ P (23 / 60 - 4 * a) + P (1 - 23 / 60 - 8 * a) := by
  set v := 1 - (23 / 60) - 4 * a with hv
  have h₀ := hc (23 / 60) (v - a - a - a) (by linarith) (by linarith) (by linarith)
  have h₁ := hc ((23 / 60) - a) (v - a - a) (by linarith) (by linarith) (by linarith)
  have h₂ := hc ((23 / 60) - a - a) (v - a) (by linarith) (by linarith) (by linarith)
  have h₃ := hc ((23 / 60) - a - a - a) v (by linarith) (by linarith) (by linarith)
  unfold windowMass at h₀ h₁ h₂ h₃
  rw [show v - a - a - a - a = 1 - 23 / 60 - 8 * a by linarith] at h₀
  rw [show (23 / 60) - a - a - a - a = 23 / 60 - 4 * a by linarith] at h₃
  have hr := reflectedShell_minimum D.hP (by linarith) 4 (by linarith : 0 ≤ v)
    (show v ≤ (23 / 60) by linarith)
  push_cast at hr
  rcases le_max_iff.mp hr with h | h <;>
    linarith only [D.hm, hv, h, h₀, h₁, h₂, h₃]

/-- The shorter remainder has density above one half. Fourteen
copies bound its mass, and reflection of thirteen copies controls
the sites left in the longer remainder. -/
private theorem join_four_donor (D : EighthJoinData U S P a)
    (hl : 1 / 15 ≤ a) {b q : ℝ} (hb : b = 1 - 23 / 60 - 8 * a)
    (hq : q = 23 / 60 - 4 * a) (hab : a ≤ b)
    (h : 17 / 60 - 4 * a ≤ P q + P b) : False := by
  have h₉ := eighth_join_low_project D (by linarith) 9 (by decide)
    (show a ≤ q by linarith) (by linarith) (by push_cast; linarith)
  push_cast at h₉
  have hp : 0 < P b := by rcases le_max_iff.mp h₉ with h' | h' <;> linarith
  have hwidth : b - a < 2 * P b := by rcases le_max_iff.mp h₉ with h' | h' <;> linarith
  obtain ⟨X⟩ := A10.exists_prefixDonor D.hP (by linarith) hp
  have hdk : X.d * X.k ≤ 1 := by
    by_contra! h'
    have h₂ : (2 : ℝ) ≤ X.d * (X.k : ℝ) := by exact_mod_cast h'
    linarith [mul_le_mul_of_nonneg_right h₂ hp.le, X.span, X.b_le]
  have hd := (Nat.le_mul_of_pos_right X.d X.k_pos).trans hdk
  have hk := (Nat.le_mul_of_pos_left X.k X.d_pos).trans hdk
  have hd₁ : X.d = 1 := le_antisymm hd X.d_pos
  have hk₁ : X.k = 1 := le_antisymm hk X.k_pos
  have hspan := X.span
  norm_num [hd₁, hk₁] at hspan
  have h₁₄ : P b ≤ 1 / 14 - a := by
    by_contra! he
    apply X.no_straddle_of_dvd D.hP (h := 14) (by omega) (by simp [hd₁])
      (Eventually.of_forall fun _ => by simp [hd₁])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd₁, hk₁]
    constructor <;> linarith [X.b_le]
  have hx := leastPositive_actualPeriod D.hP (by linarith)
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ le_rfl
  have hr := reflectRow D.hP.toIsProfile D.hP.omits hx (by decide : 1 ≤ 13) 0
    (bot := a) (top := b) (b := a) (t := q) D.ha hab D.ha (by linarith)
  norm_num [hz] at hr
  rw [max_eq_left (by linarith : q - 1 + 13 * a ≤ 0)] at hr
  rw [max_def] at hr
  split at hr <;> rcases le_max_iff.mp h₉ with h' | h' <;> linarith [X.b_le]

/-- When only the longer remainder survives, ten factors fit through
8/75. Any extra mass supplies a period whose three
reversed windows give a strict deficit. -/
private theorem join_four_low (D : EighthJoinData U S P a)
    (hl : 1 / 15 ≤ a) (hu : a ≤ 69 / 1000) (hc : LongThirdCap U S P) : False := by
  have h := join_four_reflect D hl hu (hc (leastPositive_actualPeriod D.hP (by linarith)))
  rcases le_or_gt a (1 - 23 / 60 - 8 * a) with hb | hb
  · exact join_four_donor D hl rfl rfl hb h
  rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ hb.le] at h
  have hp := eighth_join_low_project D (by linarith) 10 (by decide)
    (show a ≤ 8 / 75 by linarith) (by linarith) (by push_cast; linarith)
  push_cast at hp
  have hlt : P (8 / 75) < P (23 / 60 - 4 * a) := by
    rcases le_max_iff.mp hp with h' | h' <;> linarith
  obtain ⟨y, Y, hY, hY', hy⟩ := open_period D.hP (by norm_num) (by linarith) hlt
  have hr := eighth_join_low_reverse D (hc hy) hy.pos.le 3 le_rfl (by push_cast; linarith)
  push_cast at hr
  rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ (by linarith)] at hr
  linarith

/-- The thirteenfold projection of the residual prefix excludes
every period from three fortieths up to one twelfth. -/
private theorem join_four_gap (D : EighthJoinData U S P a)
    (hl : 69 / 1000 ≤ a) (hc : LongThirdCap U S P)
    {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y)
    (haY : a ≤ Y) (hY : 3 / 40 ≤ Y) (hY' : Y < 1 / 12) : False := by
  let t := min (23 / 60) (1 / 4 + 7 * Y / 4)
  have ht : t ≤ 23 / 60 := min_le_left _ _
  have ht' : t ≤ 1 / 4 + 7 * Y / 4 := min_le_right _ _
  have he : t = 23 / 60 ∨ t = 1 / 4 + 7 * Y / 4 := min_choice _ _
  have hq := eighth_join_low_reverse D (hc hy) hy.pos.le 4 ht (by push_cast; linarith)
  push_cast at hq
  have hA : a ≤ t - 4 * Y := by
    by_contra! hle
    rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ hle.le] at hq
    rcases he with h | h <;> linarith
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl
  have hw := profile_sub_le D.hP.toIsProfile hA
  have hcap := eighth_join_low_project D (by linarith) 13 (by decide) hA
    (by linarith) (by push_cast; linarith)
  push_cast at hcap
  rcases he with h | h <;> rcases le_max_iff.mp hcap with h' | h' <;> linarith

/-- For a period above one twelfth, pair windows of lengths Y, a, a, Y.
The prefix left below those windows exceeds its available sites. -/
private theorem join_four_mixed (D : EighthJoinData U S P a)
    (hl : 69 / 1000 ≤ a) (hc : LongThirdCap U S P)
    (hp : P (1 / 12) ≤ 13 / 120 - 3 * a / 2)
    {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y)
    (hY : 1 / 12 < Y) (hY' : Y ≤ 1 / 4 - 9 * a / 4) : False := by
  let t := min (23 / 60) ((1 + 4 * a + 3 * Y) / 4)
  have ht : t ≤ 23 / 60 := min_le_left _ _
  have ht' : t ≤ (1 + 4 * a + 3 * Y) / 4 := min_le_right _ _
  have ht₀ : 3 / 8 ≤ t := le_min (by norm_num) (by linarith)
  have houter := hc hy t (t - Y - a - a) (by linarith) (by linarith) (by linarith)
  have hinner := hc (leastPositive_actualPeriod D.hP (by linarith)) (t - Y) (t - Y - a)
    (by linarith) (by linarith) (by linarith)
  let A := t - Y - a - a - Y
  have hq : 1 / 12 - (23 / 60 - t) - (a + Y) / 2 ≤ P A := by
    unfold windowMass at houter hinner
    unfold A
    linarith [D.hm, profile_sub_le D.hP.toIsProfile ht]
  have hcap := (profile_monotone D.hP.toIsProfile
    (show A ≤ 1 / 12 by unfold A; linarith)).trans hp
  have he : t = 23 / 60 := by
    rcases min_choice (23 / 60 : ℝ) ((1 + 4 * a + 3 * Y) / 4) with he | he
    · exact he
    change t = _ at he
    linarith
  have hA : a ≤ A := by
    by_contra! hle
    rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale A hle.le] at hq
    linarith
  have hw := profile_sub_le D.hP.toIsProfile hA
  rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl] at hw
  unfold A at *
  linarith

/-- The largest member through three fortieths supplies one period.
Its reversed windows force positive mass beyond one twelfth, giving
a second period for the mixed windows. -/
theorem eighth_join_small_low_four (D : EighthJoinData U S P a)
    (hl : 1 / 15 ≤ a) (hu : a < 1 / 12) (hc : LongThirdCap U S P) : False := by
  rcases le_or_gt a (69 / 1000) with h | h
  · exact join_four_low D hl h hc
  have hx := leastPositive_actualPeriod D.hP (by linarith)
  have ha : a < 3 / 40 := lt_of_not_ge fun ha => join_four_gap D h.le hc hx le_rfl ha hu
  have hg : P (1 / 12) ≤ P (3 / 40) := by
    by_contra! he
    obtain ⟨y, Y, hY, hY', hy⟩ := open_period D.hP (by norm_num) (by norm_num) he
    exact join_four_gap D h.le hc hy (by linarith) hY.le hY'
  obtain ⟨y, Y, hy, hY, hY', hw⟩ : ∃ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y ∧
      a ≤ Y ∧ Y ≤ 3 / 40 ∧ P (1 / 12) ≤ Y - a := by
    rcases le_or_gt (P (3 / 40)) 0 with h₀ | h₀
    · exact ⟨_, a, hx, le_rfl, ha.le, by linarith⟩
    obtain ⟨y, Y, hY, hY', hP, hlim, _, hmem⟩ := exists_prefixTop D.hP (by norm_num) h₀
    refine ⟨y, Y, ⟨hmem.mono fun _ hn => (mem_prefixMembers.mp hn.2.1).2, hlim,
      by linarith⟩, hY, hY', ?_⟩
    have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl
    linarith [profile_sub_le D.hP.toIsProfile hY]
  have hq := eighth_join_low_reverse D (hc hy) hy.pos.le 4
    (show 1 / 4 + 7 * Y / 4 ≤ 23 / 60 by linarith) (by push_cast; linarith)
  push_cast at hq
  rw [show 1 / 4 + 7 * Y / 4 - 4 * Y = 1 / 4 - 9 * Y / 4 by linarith] at hq
  have hmore : P (1 / 12) < P (1 / 4 - 9 * Y / 4) := by linarith
  have hlt : 1 / 12 < 1 / 4 - 9 * Y / 4 :=
    lt_of_not_ge fun he => hmore.not_ge (profile_monotone D.hP.toIsProfile he)
  have hp : P (1 / 12) ≤ 13 / 120 - 3 * a / 2 := by
    linarith [profile_sub_le D.hP.toIsProfile hlt.le]
  obtain ⟨z, Z, hZ, hZ', hz⟩ := open_period D.hP (by norm_num) hlt.le hmore
  exact join_four_mixed D h.le hc hp hz hZ (by linarith)

end Erdos361.Reciprocal
