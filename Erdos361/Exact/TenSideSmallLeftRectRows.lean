module

public import Erdos361.Exact.TenSideSmallData
public import Erdos361.Exact.ThirteenJoinRectanglesRows
public import Erdos361.Certificates.Row26Left.RectangleUpperData
import all Erdos361.Exact.ThirteenJoinRectanglesRows
import all Erdos361.UpperBound.Rows.Row26.LeftRectangleUpper
import Erdos361.UpperBound.Rows.T5b.Lev
import Erdos361.UpperBound.Rows.T5b.Reverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upper rectangle rows through seven twenty-thirds

The doubled and rated tripled estimates control window pairs.
The seventh powers use the early and fourth-window bounds on
this side of the split. The translated interval estimates on
shorter prefixes are independent of the ramp score.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared Row26 Certificates Certificates.MovingCells
open Certificates.Row26Left.RectangleLow (Geometry Rule)
open Certificates.Row26Left.RectangleUpper

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem ten_side_left_rect_row {B : Geometry} {kind : UpperRule} {r : Row}
    (D : TenSideSmallData U S P a s) (hs₁ : s ≤ 7 / 23) (haL : 7 / 250 ≤ a)
    (hDouble : WindowPairCap P a) (hg : ThirteenRatedGate P a s)
    (hEight : ∀ t : ℝ, 1 / 40 ≤ a → 0 ≤ t → 8 * t ≤ 1 + a → windowMass P a t ≤ a / 7)
    (hEarly : ∀ {t : ℝ}, a ≤ 29 / 1000 → 0 ≤ t → t ≤ 7 / 23 - 6 * (7 / 250) →
      7 * t ≤ 1 + a → windowMass P a t ≤ 4 / 25 * a)
    (hFourth : ∀ {t : ℝ}, 77 / 2000 ≤ a → 0 ≤ t → t ≤ 7 / 23 - 4 * (77 / 2000) →
      7 * t ≤ 1 + a → windowMass P a t ≤ 4 / 25 * a)
    (hsl : (B.s0.val : ℝ) ≤ s) (hsr : s ≤ B.s1.val)
    (hal : (B.a0.val : ℝ) ≤ a) (har : a ≤ B.a1.val) (hreach : s ≤ ((B.bins : ℝ) + 1) * a)
    (hok : upperRowOK B (kind, r) = true) :
    ∑ i ∈ Finset.range B.bins, coeff r i * windowMass P a (s - i * a) ≤ rectangleCost B r s a := by
  obtain ⟨hkind, hrows⟩ := Bool.and_eq_true_iff.mp hok
  simp only [decide_eq_true_eq] at hrows
  obtain ⟨hp, hn, c00, c01, c10, c11⟩ := hrows
  change r.pos = positiveUpper B.bins kind at hp
  change r.neg = negativeUpper kind at hn
  have c00' : (r.cost00.val : ℝ) = upperCap kind B.s0.val B.a0.val := by exact_mod_cast c00
  have c01' : (r.cost01.val : ℝ) = upperCap kind B.s0.val B.a1.val := by exact_mod_cast c01
  have c10' : (r.cost10.val : ℝ) = upperCap kind B.s1.val B.a0.val := by exact_mod_cast c10
  have c11' : (r.cost11.val : ℝ) = upperCap kind B.s1.val B.a1.val := by exact_mod_cast c11
  have pay (p q c : ℝ) (hcap : ∀ x y : ℚ, p * x + q * y + c ≤ (upperCap kind x y : ℝ)) :
      p * s + q * a + c ≤ rectangleCost B r s a :=
    affine_cost hsl hsr hal har
      (by simpa only [c00'] using hcap B.s0.val B.a0.val)
      (by simpa only [c01'] using hcap B.s0.val B.a1.val)
      (by simpa only [c10'] using hcap B.s1.val B.a0.val)
      (by simpa only [c11'] using hcap B.s1.val B.a1.val)
  have ha : 0 < a := by linarith only [haL]
  have hsMin := D.hl
  have hsMax := D.hu.le
  have hP := D.hP
  have hclass := D.hS
  let m (i : ℕ) := windowMass P a (s - (i : ℝ) * a)
  change ∑ i ∈ Finset.range B.bins, coeff r i * m i ≤ rectangleCost B r s a
  cases kind with
  | base rule =>
    refine rectangle_base_row_of_gates (kind := rule) hP hclass hsMin hsMax (by linarith only [haL])
      (fun t u ht _ hu _ => hDouble t u ht hu) ?_ hEight
      hsl hsr hal har hreach ?_
    · intro u v hu hus hv hvs hb
      have hweak : (359 / 1000 : ℝ) * a ≤ 48 / 133 * a :=
        mul_le_mul_of_nonneg_right (by norm_num) ha.le
      exact (rectangle_full hg u v hu hus hv hvs hb).trans hweak
    · exact hok
  | tripled i j g =>
    obtain ⟨hij, hj, hshort⟩ : i ≤ j ∧ j < B.bins ∧
        (g.val = 0 ∨ B.s1.val ≤ ((j : ℚ) + 1 + width g) * B.a0.val) := of_decide_eq_true hkind
    have hsmall : strength g = .full ∨ s - (j : ℝ) * a ≤ (1 + (width g : ℝ)) * a := by
      rcases hshort with hg | hg
      · left
        have hz : g = 0 := Fin.ext hg
        subst g
        rfl
      · right
        have h : (B.s1.val : ℝ) ≤ ((j : ℝ) + 1 + (width g : ℝ)) * B.a0.val := by exact_mod_cast hg
        have hg₀ : 0 ≤ ((j : ℝ) + 1 + (width g : ℝ)) := by fin_cases g <;> norm_num [width] <;> positivity
        have hm := mul_le_mul_of_nonneg_left hal hg₀
        linarith only [h, hm, hsr]
    have h := rectangle_tripled (g := strength g) hP ha (by linarith) hsMax hg hij
      (by simpa only [width_eq] using hsmall)
    rw [rate_eq] at h
    have hgap : s - (i : ℝ) * a + (s - (j : ℝ) * a) - (1 + a) / 3 =
        2 * s - 1 / 3 - ((i : ℝ) + j + 1 / 3) * a := by ring
    rw [hgap] at h
    let ρ : ℝ := rate g
    let loss : ℝ := if i = j then 1 else 1 / 2
    have hloss : 0 ≤ loss := by dsimp [loss]; split <;> norm_num
    have hcapR (x y : ℚ) : (upperCap (.tripled i j g) x y : ℝ) =
        ρ * y + loss * max 0 (2 * x - 1 / 3 - ((i : ℝ) + j + 1 / 3) * y) := by
      simp only [upperCap, Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_sub, Rat.cast_div,
        Rat.cast_natCast, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, apply_ite, ρ, loss]
    have hL : ρ * a ≤ rectangleCost B r s a := by
      have H := pay 0 ρ 0 (fun x y => by
        rw [hcapR, zero_mul, zero_add, add_zero]
        exact le_add_of_nonneg_right (mul_nonneg hloss (le_max_left _ _)))
      simpa using H
    have hR : ρ * a + loss * (2 * s - 1 / 3 - ((i : ℝ) + j + 1 / 3) * a) ≤ rectangleCost B r s a := by
      have H := pay (2 * loss) (ρ - loss * ((i : ℝ) + j + 1 / 3)) (-(loss * (1 / 3)))
        (fun x y => by
          rw [hcapR]
          have h := mul_le_mul_of_nonneg_left
            (le_max_right (0 : ℝ) (2 * x - 1 / 3 - ((i : ℝ) + j + 1 / 3) * y)) hloss
          linarith only [h])
      linarith only [H]
    have hcharge : ∀ x : ℝ, max 0 x / (if i = j then (1 : ℝ) else 2) = loss * max 0 x := by
      intro x
      by_cases hx : i = j
      · simp [loss, hx]
      · simp [loss, hx]
        ring
    rw [hcharge, mul_max_of_nonneg _ _ hloss, mul_zero, add_max, add_zero] at h
    simpa only [coeff, hp, hn, positiveUpper, negativeUpper, List.count_nil, Nat.cast_zero,
      sub_zero, pair_count, hj, hij.trans_lt hj, ite_true, m, ρ] using h.trans (max_le hL hR)
  | seven i =>
    obtain ⟨hi, hbudget, hcase⟩ : i < B.bins ∧ 7 * (B.s1.val - i * B.a0.val) ≤ 1 + B.a0.val ∧
        ((i = 6 ∧ B.a1.val ≤ 29 / 1000) ∨ (4 ≤ i ∧ 77 / 2000 ≤ B.a0.val)) := of_decide_eq_true hkind
    have hbud : 7 * ((B.s1.val : ℝ) - i * B.a0.val) ≤ 1 + B.a0.val := by exact_mod_cast hbudget
    have hmul := mul_le_mul_of_nonneg_left hal (Nat.cast_nonneg (α := ℝ) i)
    have hb : 7 * (s - (i : ℝ) * a) ≤ 1 + a := by linarith only [hbud, hmul, hal, hsr]
    have hm : m i ≤ 4 / 25 * a := by
      by_cases ht : 0 ≤ s - (i : ℝ) * a
      · rcases hcase with ⟨rfl, h29⟩ | ⟨hi₀, ha₀⟩
        · have h29' : (B.a1.val : ℝ) ≤ 29 / 1000 := by
            simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h29
          exact hEarly (har.trans h29') ht
            (by norm_num; linarith only [haL, hs₁]) hb
        · have hi₀' : (4 : ℝ) ≤ i := by exact_mod_cast hi₀
          have ha₀' : (77 / 2000 : ℝ) ≤ B.a0.val := by
            simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr ha₀
          have hA := ha₀'.trans hal
          exact hFourth hA ht
            (by nlinarith only [hs₁, hA, mul_le_mul_of_nonneg_right hi₀' ha.le]) hb
      · have ht' := le_of_not_ge ht
        dsimp [m, windowMass]
        rw [profile_of_nonpos hP.toIsProfile ht', profile_of_nonpos hP.toIsProfile (by linarith), sub_self]
        linarith
    have hcap : 4 / 25 * a ≤ rectangleCost B r s a := by
      simpa using pay 0 (4 / 25) 0 (fun x y => by
        norm_num [upperCap, Rat.cast_div, Rat.cast_mul])
    simpa only [coeff, hp, hn, positiveUpper, negativeUpper, List.count_nil, Nat.cast_zero,
      sub_zero, single_count, hi, ite_true] using hm.trans hcap
  | donor i cap horizon =>
    simp only [upperRuleOK, Bool.and_eq_true, decide_eq_true_eq] at hkind
    obtain ⟨⟨hExtra, hSteps⟩, hi, hhoriz, htop⟩ := hkind
    have hh : (1 : ℝ) ≤ ((horizon : ℝ) + 1) * B.a0.val := by exact_mod_cast hhoriz
    have htop' : (i : ℝ) * B.a1.val ≤ B.s1.val := by exact_mod_cast htop
    have himul := mul_le_mul_of_nonneg_left har (Nat.cast_nonneg (α := ℝ) i)
    have h := T5b.levScore (B := donorBox B i cap horizon) hExtra
      (fun d hd => List.all_eq_true.mp hSteps d hd) hh rfl hP (hclass.mono fun _ h => h.1)
      hsl hsr hal har (by simp [donorBox])
      (by
        norm_num [donorBox, LevBranches.Box.top, SQ.val_ofNQ, SQ.val_ofNat, SQ.val_negate]
        linarith only [htop', himul]) (by simp [donorBox])
    have hP' : P (s - i * a) ≤ (cap.val : ℝ) := by
      norm_num [donorBox, LevBranches.Box.top, SQ.val_ofNQ, SQ.val_ofNat, SQ.val_negate] at h
      exact (profile_monotone hP.toIsProfile (by linarith only [hsr])).trans h
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - B.bins * a)
      (by linarith only [hreach])
    have hcap : (cap.val : ℝ) ≤ rectangleCost B r s a := by
      simpa using pay 0 0 cap.val (fun x y => by simp [upperCap])
    simp only [coeff, hp, hn, positiveUpper, negativeUpper, List.count_nil, Nat.cast_zero, sub_zero]
    rw [suffix_count m B.bins i hi, Finset.sum_Ico_eq_sub _ hi]
    dsimp [m]
    rw [sum_windowMass_range, sum_windowMass_range, hzero]
    linarith only [hP', hcap]

end Erdos361.Reciprocal
