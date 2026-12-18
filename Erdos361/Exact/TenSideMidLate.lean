module

public import Erdos361.Exact.TenSideMidData
import Erdos361.UpperBound.Rows.Row3.Doubling
import Erdos361.UpperBound.Rows.Row3.LateGrowth
import Erdos361.UpperBound.Rows.Row3.Ninefold
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The ninefold and doubled-growth ranges at the order-ten switch

The fixed-order estimates split at support density `3/25`. Below it the
prefix bound suffices. Above it the doubled window absorbs the extra
prefix mass, except for a single label at order eight.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Row3

/-- A prefix and its doubled window exceeding both budgets force a single
label at order eight. -/
private theorem late_support {a q x w : ℝ} {e j : ℕ} (he : 0 < e) (he6 : ¬e ∣ 60060)
    (hj : 1 ≤ j) (ha : 0 < a) (hqa : a ≤ q) (hq : q ≤ 2 * a)
    (hx : 3 / 25 * (q - a) < x) (hd : 3 / 25 * (q - 3 * a) + a / 16 < x - w)
    (hp : x * e ≤ j * (q - a)) (hw : ((2 * j - 1 : ℕ) : ℝ) * a ≤ e * w) :
    e = 8 ∧ j = 1 := by
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  have hρ : 3 / 25 * (e : ℝ) < j := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hqa)
    linarith only [mul_lt_mul_of_pos_right hx hepos, hp]
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hw
  have hcost : 3 / 25 * (e : ℝ) * (q - 3 * a) + (e : ℝ) / 16 * a <
      j * (q - 3 * a) + a := by
    linarith only [mul_lt_mul_of_pos_right hd hepos, hp, hw]
  rcases le_or_gt 16 e with he16 | he16
  · have he16' : (16 : ℝ) ≤ e := by exact_mod_cast he16
    have h1 := mul_le_mul_of_nonpos_right hρ.le (by linarith : q - 3 * a ≤ 0)
    linarith only [hcost, h1, mul_le_mul_of_nonneg_right he16' ha.le]
  rcases le_or_gt 2 j with hj2 | hj2
  · have hj2' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    have h1 := mul_le_mul_of_nonpos_right hj2' (by linarith : q - 3 * a ≤ 0)
    rcases small_orders he6 he he16 with rfl | rfl <;> norm_num at hcost <;>
      linarith only [hcost, h1, hq, ha]
  have hj1 : j = 1 := by omega
  refine ⟨?_, hj1⟩
  rcases small_orders he6 he he16 with h | rfl
  · exact h
  · norm_num [hj1] at hρ

/-- Equality at `67/220` is impossible from scale `24/385` through the
upper end of the middle range. -/
theorem ten_side_mid_late {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (D : TenSideMidSwitch U S P a) (ha : 24 / 385 ≤ a)
    (hsix : ∀ t, 6 * t ≤ 1 + a → windowMass P a t ≤ 1 / 6 * a) : False := by
  have h60060 := D.hS.mono fun _ h => h.1
  have hb := D.hb
  have hm := D.hm
  have ha0 : 0 < a := by linarith
  have htel : P (67 / 220) = windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) +
      windowMass P a (67 / 220 - 2 * a) + windowMass P a (67 / 220 - 3 * a) := by
    rw [windowTelescoping D.hP (67 / 220) 4 (by norm_num; linarith)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hz1 := D.hp (67 / 220 - a) (67 / 220 - a) (by linarith) (by linarith) (by linarith)
  have hz02 := D.hp (67 / 220) (67 / 220 - 2 * a) (by norm_num) (by linarith) (by linarith)
  rcases lt_or_ge a (108 / 1705) with h | h
  · linarith [late_ninefold D.hP h60060 ha h.le]
  let t := min (67 / 220 - 2 * a) ((1 + a) / 6)
  let q := min (67 / 220 - 3 * a) ((1 + a - 2 * (67 / 220)) / 4)
  have htc : t ≤ 67 / 220 - 2 * a := min_le_left _ _
  have ht6 : 6 * t ≤ 1 + a := by linarith only [show t ≤ (1 + a) / 6 from min_le_right _ _]
  have hq3 : q ≤ 67 / 220 - 3 * a := min_le_left _ _
  have hq2 : q ≤ (1 + a - 2 * (67 / 220)) / 4 := min_le_right _ _
  have hqa : a ≤ q := le_min (by linarith) (by linarith)
  have hcuts :
      5 * a / 6 + (67 / 220 - 3 * a - q) + (67 / 220 - 2 * a - t) / 2 < 3 / 55 ∧
      3 * a / 4 + (67 / 220 - 3 * a - q) + 3 / 25 * (q - a) < 3 / 55 ∧
      11 * a / 12 + (67 / 220 - 3 * a - q) + (67 / 220 - 2 * a - t) +
        3 / 25 * (q - 3 * a) + a / 16 < 3 / 55 := by
    dsimp only [t, q]
    rcases le_total a (7 / 110) with h7 | h7
    · rw [min_eq_right (by linarith), min_eq_right (by linarith)]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
      exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hdiv, hsmall, hlarge⟩ := hcuts
  have hx := leastPositive_actualPeriod D.hP ha0
  obtain ⟨-, hlip, -⟩ := windowMassBounds U S P _ a D.hP.toIsProfile hx
  have hz0w := D.hp (67 / 220) (2 * q) (by norm_num) (by linarith) (by linarith)
  have hz2 := hlip t (67 / 220 - 2 * a) htc
  have hz3 := hlip q (67 / 220 - 3 * a) hq3
  have h6 := hsix t ht6
  rcases doubled_dichotomy (q := q) D.hP ha0 h60060 (by linarith) (by linarith) with hgrow |
    ⟨e, B, he, he60060, h0B, hw, hprefix, hmiss, htail, -, -⟩
  · linarith only [hm, htel, hz1, hz02, hz0w, hz2, hz3, h6, hgrow, hdiv]
  have hP3 : windowMass P a (67 / 220 - 3 * a) ≤ P q + (67 / 220 - 3 * a - q) := by
    have h0 := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (67 / 220 - 3 * a - a)
      (by linarith)
    unfold windowMass
    linarith only [h0, profile_sub_le D.hP.toIsProfile hq3]
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0B⟩
  obtain ⟨rfl, hB1⟩ := late_support he he60060 hj ha0 hqa (by linarith)
    (by linarith only [hm, htel, hz1, hz02, hP3, hsmall])
    (by linarith only [hm, htel, hz1, hz0w, hz2, h6, hP3, hlarge]) (hprefix q hqa le_rfl) hw
  obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hB1
  obtain rfl : r = 0 := (Finset.mem_singleton.mp h0B).symm
  have h8 := eight_one D.hP h60060 (hmiss.mono fun _ hn h0 => hn (by rw [h0]; decide))
    ((htail (1 / 6) (by linarith)).mono fun _ hn y hy hyH => hn y (by rw [hy]; decide) hyH)
    (by linarith)
  linarith only [h8, hm, h]

end Erdos361.Reciprocal
