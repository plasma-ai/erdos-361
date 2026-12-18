module

public import Erdos361.Exact.EighthPlateauSmallReverse
public import Erdos361.UpperBound.Rows.Row17.Reverse
import Erdos361.Exact.EighthPlateauSmallPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Projecting a retained prefix and its initial segments -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Once the retained prefix fits in one period, either the phase
bound or the physical width times the support fraction suffices. -/
theorem eighth_plateau_one (D : EighthPlateauData U S P a s) {t q : ℝ}
    (h : ℕ) (hh : 1 ≤ h) (ht : a ≤ t) (hu : t ≤ 2 * a) (hb : h * t ≤ 1 + a)
    (hr : ∀ e r : ℕ, 8 ≤ e → ¬ e ∣ 420 → h * r + 2 ≤ e + h → (r : ℝ) ≤ q * e) :
    P t ≤ max (a / h) (q * (t - a)) := by
  rcases le_or_gt (P t) (a / h) with hw | hw
  · exact le_max_of_le_left hw
  have hz : a / h < windowMass P a t := by
    rw [windowMass, profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (t - a) (by linarith),
      sub_zero]
    exact hw
  have h₀ := D.ha.le.trans ht
  exact le_max_of_le_right (by
    simpa only [max_eq_right (sub_nonneg.mpr ht)] using
      eighth_plateau_power D h hh h₀ hb hr hz t h₀ le_rfl)

/-- With fourteen or more slots a quotient of order at least eight
can use no more than an eighth of the available sites. -/
private theorem eighth_plateau_many (D : EighthPlateauData U S P a s)
    (hc : WindowPairCap P a) (k h : ℕ) (hh : 14 ≤ h)
    (hg : 8 / 15 ≤ (2 * (k : ℝ) - 1) * a)
    (ht : a ≤ 23 / 60 - k * a) (hu : 23 / 60 - k * a ≤ 2 * a)
    (hb : h * (23 / 60 - k * a) ≤ 1 + a)
    (h₁ : a / h < 1 / 12 - k * a / 4)
    (h₂ : (23 / 60 - k * a - a) / 8 < 1 / 12 - k * a / 4) : False := by
  have hp := eighth_plateau_fixed D hc k le_rfl (by linarith)
  have hw := eighth_plateau_one D (q := 1 / 8) h (by omega) ht hu hb (by
    intro e r he _ hr
    have hv := Nat.mul_le_mul_right (r - 1) hh
    have hr' : 8 * r ≤ e := by
      by_cases hx : 1 ≤ r
      · rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at hv
        omega
      omega
    have : (8 : ℝ) * r ≤ e := by exact_mod_cast hr'
    linarith)
  rcases le_max_iff.mp hw with hx | hx <;> linarith

/-- At the transition from seven to six windows, the tenfold
projection on the longer prefix also bounds the shorter prefix.
The two physical width estimates cannot hold simultaneously. -/
private theorem eighth_plateau_ten (D : EighthPlateauData U S P a s)
    (hc : WindowPairCap P a) (hp : Row17.SparsePrefix P (2 / 5))
    (hl : 1149 / 25000 ≤ a) (hu : a ≤ 47 / 1000) : False := by
  let t := 1 / 4 - 13 * a / 4
  let u := 23 / 60 - 7 * a
  have h₆ : 5 * a / 4 - 1 / 20 ≤ P t := by
    have h := eighth_plateau_fixed D hc 6
      (show 1 / 4 + 11 * a / 4 ≤ 23 / 60 by linarith) (by push_cast; linarith)
    push_cast at h
    rw [show 1 / 4 + 11 * a / 4 - 6 * a = t by unfold t; ring] at h
    linarith
  have h₇ : 1 / 12 - 7 * a / 4 ≤ P u := by
    have h := eighth_plateau_fixed D hc 7 le_rfl (by push_cast; linarith)
    push_cast at h
    unfold u
    linarith
  have hcap := (profile_monotone D.hP.toIsProfile
    (show t - a ≤ 547 / 10000 by unfold t; linarith)).trans
      (hp _ (by norm_num) (by norm_num))
  norm_num [Row17.prefixCap] at hcap
  have hz : a / 10 < windowMass P a t := by unfold windowMass; linarith
  have hr (e r : ℕ) (he : 8 ≤ e) (hd : ¬ e ∣ 420) (hr : 10 * r + 2 ≤ e + 10) :
      (r : ℝ) ≤ 2 / 13 * e := by
    have h12 : e ≠ 12 := by rintro rfl; exact hd (by decide)
    have h : (13 : ℝ) * r ≤ 2 * e := by exact_mod_cast (show 13 * r ≤ 2 * e by omega)
    linarith
  have h₀ : 0 ≤ t := by unfold t; linarith
  have hcut := eighth_plateau_power D 10 (by decide) h₀
    (by push_cast; unfold t; linarith) hr (by simpa using hz)
  have h₁ := hcut t h₀ le_rfl
  have h₂ := hcut u (by unfold u; linarith) (by unfold u t; linarith)
  rw [max_eq_right (by unfold t; linarith)] at h₁
  rw [max_eq_right (by unfold u; linarith)] at h₂
  unfold t u at *
  linarith

/-- A single short prefix works at the eight-window transition.
For seven windows use successively longer projections, then compare
the seven-window and six-window remainders. -/
theorem eighth_plateau_project (D : EighthPlateauData U S P a s)
    (hc : WindowPairCap P a) (hp : Row17.SparsePrefix P (2 / 5))
    (h : 39 / 1000 ≤ a ∧ a ≤ 1 / 25 ∨ 9 / 200 ≤ a ∧ a ≤ 47 / 1000) : False := by
  rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · apply eighth_plateau_many D hc 8 14 (by decide) <;> push_cast <;> linarith
  rcases le_total a (1 / 22) with h | h
  · apply eighth_plateau_many D hc 7 15 (by decide) <;> push_cast <;> linarith
  rcases le_total a (1149 / 25000) with h' | h'
  · apply eighth_plateau_many D hc 7 16 (by decide) <;> push_cast <;> linarith
  exact eighth_plateau_ten D hc hp h' hu

end Erdos361.Reciprocal
