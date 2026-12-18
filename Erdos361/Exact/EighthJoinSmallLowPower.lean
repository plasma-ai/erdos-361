module

public import Erdos361.Exact.EighthJoinData
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Retained prefixes at the switch to the order-five rise -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Reverse the windows and charge the portion above them at full density. -/
theorem eighth_join_low_reverse (D : EighthJoinData U S P a) {Y t : ℝ}
    (hc : WindowPairCap P Y) (hY : 0 ≤ Y) (k : ℕ) (ht : t ≤ 23 / 60)
    (hb : 4 * t ≤ 1 + (2 * k - 1) * Y) :
    1 / 12 - (23 / 60 - t) - k * Y / 4 ≤ P (t - k * Y) := by
  have hw := reverseWindows D.hP.toIsProfile hY hc t k (by linarith) (by linarith)
  rw [sum_windowMass_range] at hw
  linarith [D.hm, profile_sub_le D.hP.toIsProfile ht]

/-- For at least nine copies, a stabilizer quotient occupies at most
two thirteenths of the classes. Orders eleven and twelve divide the target. -/
private theorem low_rank {e r h : ℕ} (he : 0 < e) (hd : ¬ e ∣ 4620) (hh : 9 ≤ h)
    (hr : h * r + 2 ≤ e + h) : (r : ℝ) ≤ 2 / 13 * e := by
  have he8 : 8 ≤ e := by
    by_contra! h
    interval_cases e <;> exact hd (by decide)
  have h11 : e ≠ 11 := by rintro rfl; exact hd (by decide)
  have h12 : e ≠ 12 := by rintro rfl; exact hd (by decide)
  have h₁ := Nat.mul_le_mul_right (r - 1) hh
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at h₁
  have h₂ : (13 : ℝ) * r ≤ 2 * e := by exact_mod_cast (show 13 * r ≤ 2 * e by omega)
  linarith

/-- An excess in the projected power gives one fixed quotient
for all subintervals below the cutoff. -/
theorem eighth_join_low_power (D : EighthJoinData U S P a) (ha : 0 < a) {t : ℝ}
    (h : ℕ) (hh : 9 ≤ h) (ht : 0 ≤ t) (hb : h * t ≤ 1 + a)
    (hz : a / h < windowMass P a t) :
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ t → P v - P u ≤ 2 / 13 * (v - u) := by
  have hh' : 1 ≤ h := by omega
  obtain ⟨e, T, b, w, C, he, hd, -, hr, -, -, -, -, -, -, hT, -, hev⟩ :=
    Row3.exists_powerIndexOn (h := h) (β := 1 / h) D.hP (leastPositive_actualPeriod D.hP ha)
      (D.hS.mono fun _ hn => hn.1) (by decide) hh'
      (by rw [mul_one_div, div_self (by positivity)]) ht hb
      (by rwa [div_mul_eq_mul_div, one_mul])
  have hc := low_rank he hd hh hr
  intro u v hu huv hvt
  have hbound (x : ℝ) (hux : u ≤ x) (hxt : x < t) : P x - P u ≤ 2 / 13 * (x - u) := by
    have hx := (tendsto_floor_mul_div D.hP.le_atTop (hu.trans hux)).eventually_lt hT hxt
    have hw := T3.mul_shell_le_of_classes D.hP hu hux (fun _ => C)
      (Eventually.of_forall fun _ => le_rfl) (by
        filter_upwards [hev, hx, D.hP.le_atTop (eventually_gt_atTop 0)] with n hn hcut hn₀ z hz _ hzE
        have hlt : ⌊x * n⌋₊ < T n := by
          exact_mod_cast (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn₀)).mp hcut
        rw [← hn.2.2.2.2.1, ← ZMod.cast_natCast hn.2.2.2.1 z]
        exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz (hzE.trans hlt.le)))
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr he : (0 : ℝ) < e)
    linarith only [hw, mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hux)]
  rcases huv.eq_or_lt with rfl | h
  · simp
  by_contra! hv
  obtain ⟨x, hx, hxv⟩ := exists_between (max_lt h
    (show v - (P v - P u - 2 / 13 * (v - u)) < v by linarith))
  obtain ⟨hux, hlow⟩ := max_lt_iff.mp hx
  linarith only [hlow, hxv, profile_sub_le D.hP.toIsProfile hxv.le, hbound x hux.le (hxv.trans_le hvt)]

/-- A retained prefix inside one period is its own projected window. -/
theorem eighth_join_low_project (D : EighthJoinData U S P a) (ha : 0 < a) {t : ℝ}
    (h : ℕ) (hh : 9 ≤ h) (ht : a ≤ t) (hu : t ≤ 2 * a) (hb : h * t ≤ 1 + a) :
    P t ≤ max (a / h) (2 / 13 * (t - a)) := by
  rcases le_or_gt (P t) (a / h) with hw | hw
  · exact le_max_of_le_left hw
  have hz : a / h < windowMass P a t := by
    rw [windowMass, profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (t - a) (by linarith),
      sub_zero]
    exact hw
  have hm := eighth_join_low_power D ha h hh (ha.le.trans ht) hb hz a t ha.le ht le_rfl
  rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl, sub_zero] at hm
  exact le_max_of_le_right hm

end Erdos361.Reciprocal
