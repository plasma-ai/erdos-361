module

public import Erdos361.Exact.EighthPlateauSmallProject
import Erdos361.Exact.EighthPlateauSmallPower
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two reflected strings of four windows at minimum one fifteenth -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Reflect the top cutoff in the target minus four periods. Both
prefixes retain a bottom interval after the four pairs cancel. -/
private theorem eighth_fifteen_reflect (D : EighthPlateauData U S P a s)
    (hl : 1 / 15 ≤ a) (hu : a ≤ 69 / 1000) (hc : WindowPairCap P a)
    {u : ℝ} (hs : s ≤ u) (ht : u ≤ 23 / 60) :
    2 / 3 - 4 * a - u ≤ P (u - 4 * a) + P (1 - u - 8 * a) := by
  set v := 1 - u - 4 * a with hv
  have h₀ := hc u (v - a - a - a) (by linarith [D.hl]) (by linarith) (by linarith)
  have h₁ := hc (u - a) (v - a - a) (by linarith [D.hl]) (by linarith) (by linarith)
  have h₂ := hc (u - a - a) (v - a) (by linarith [D.hl]) (by linarith) (by linarith)
  have h₃ := hc (u - a - a - a) v (by linarith [D.hl]) (by linarith) (by linarith)
  unfold windowMass at h₀ h₁ h₂ h₃
  rw [show v - a - a - a - a = 1 - u - 8 * a by linarith] at h₀
  rw [show u - a - a - a - a = u - 4 * a by linarith] at h₃
  have hsum : P u + P v ≤ 2 * a + P (u - 4 * a) + P (1 - u - 8 * a) := by
    linarith only [h₀, h₁, h₂, h₃]
  have hr := reflectedShell_minimum D.hP D.ha 4 (by linarith : 0 ≤ v)
    (show v ≤ u by linarith [D.hl])
  push_cast at hr
  have hm := profile_monotone D.hP.toIsProfile hs
  rcases le_max_iff.mp hr with h | h <;> linarith only [D.hm, hm, hsum, hv, h]

/-- The lower remainder is too dense for a nontrivial step. Its
fourteenfold interval bounds its mass, and reflection of thirteen
copies excludes enough sites from the other remainder. -/
private theorem eighth_fifteen_donor (D : EighthPlateauData U S P a s)
    (hl : 1 / 15 ≤ a) {b q : ℝ} (hb : b = 1 - 23 / 60 - 8 * a)
    (hq : q = 23 / 60 - 4 * a) (hab : a ≤ b)
    (h : 17 / 60 - 4 * a ≤ P q + P b) (h₉ : P q ≤ a / 9) : False := by
  have hp : 0 < P b := by linarith
  have hwidth : b - a < 2 * P b := by linarith
  obtain ⟨X⟩ := A10.exists_prefixDonor D.hP (by linarith) hp
  have hdk : X.d * X.k ≤ 1 := by
    by_contra! h
    have h₂ : (2 : ℝ) ≤ X.d * (X.k : ℝ) := by exact_mod_cast h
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
      (Filter.Eventually.of_forall fun _ => by simp [hd₁])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd₁, hk₁]
    constructor <;> linarith [X.b_le]
  have hx := leastPositive_actualPeriod D.hP D.ha
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ le_rfl
  have hr := reflectRow D.hP.toIsProfile D.hP.omits hx (by decide : 1 ≤ 13) 0
    (bot := a) (top := b) (b := a) (t := q) D.ha.le hab D.ha.le (by linarith)
  norm_num [hz] at hr
  rw [max_eq_left (by linarith : q - 1 + 13 * a ≤ 0)] at hr
  rw [max_def] at hr
  split at hr <;> linarith [X.b_le]

/-- Below the switch the ninefold projection controls both remainders
at once. Above it the shorter remainder vanishes and ten factors fit
after trimming the longer one. -/
theorem eighth_plateau_fifteen_low (D : EighthPlateauData U S P a s)
    (hl : 1 / 15 ≤ a) (hu : a ≤ 69 / 1000) (hc : LongThirdCap U S P) : False := by
  have hcap := hc (leastPositive_actualPeriod D.hP D.ha)
  rcases le_or_gt a (1 - 23 / 60 - 8 * a) with hb | hb
  · let q := 23 / 60 - 4 * a
    let b := 1 - 23 / 60 - 8 * a
    have hab : a ≤ b := hb
    have hbq : b ≤ q := by unfold b q; linarith
    have hq : q = 23 / 60 - 4 * a := rfl
    have h := eighth_fifteen_reflect D hl hu hcap D.hu.le le_rfl
    have hsum : 17 / 60 - 4 * a ≤ P q + P b := by unfold q b; linarith
    rcases le_or_gt (P q) (a / 9) with h₉ | h₉
    · exact eighth_fifteen_donor D hl rfl hq hab hsum h₉
    have hz : a / 9 < windowMass P a q := by
      rw [windowMass, profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
        (q - a) (by linarith), sub_zero]
      exact h₉
    have hq₀ := D.ha.le.trans (hab.trans hbq)
    have hproj := eighth_plateau_power D (q := 2 / 11) 9 (by decide) hq₀
      (by push_cast; linarith) (by
        intro e r he _ hr
        have h : (11 : ℝ) * r ≤ 2 * e := by exact_mod_cast (show 11 * r ≤ 2 * e by omega)
        linarith only [h]) (by simpa using hz)
    have h₁ := hproj q hq₀ le_rfl
    have h₂ := hproj b (D.ha.le.trans hab) hbq
    rw [max_eq_right (sub_nonneg.mpr (hab.trans hbq))] at h₁
    rw [max_eq_right (sub_nonneg.mpr hab)] at h₂
    unfold b at *
    linarith
  · let u := max s (max (1 - 9 * a) ((1 + 41 * a) / 10))
    have hus : s ≤ u := le_max_left _ _
    have hu₁ : 1 - 9 * a ≤ u := (le_max_left _ _).trans (le_max_right _ _)
    have hu₂ : (1 + 41 * a) / 10 ≤ u := (le_max_right _ _).trans (le_max_right _ _)
    have huc : u < 23 / 60 := max_lt D.hu (max_lt (by linarith) (by linarith))
    have h := eighth_fifteen_reflect D hl hu hcap hus huc.le
    rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
      (1 - u - 8 * a) (by linarith)] at h
    have h₁₀ := eighth_plateau_one D (q := 2 / 13) 10 (by decide)
      (show a ≤ (1 + a) / 10 by linarith) (by linarith) (by push_cast; linarith) (by
        intro e r he hno hr
        have h12 : e ≠ 12 := by rintro rfl; exact hno (by decide)
        have h : (13 : ℝ) * r ≤ 2 * e := by exact_mod_cast (show 13 * r ≤ 2 * e by omega)
        linarith only [h])
    push_cast at h₁₀
    have ht := profile_sub_le D.hP.toIsProfile (show (1 + a) / 10 ≤ u - 4 * a by linarith)
    rcases le_max_iff.mp h₁₀ with h' | h' <;> linarith

end Erdos361.Reciprocal
