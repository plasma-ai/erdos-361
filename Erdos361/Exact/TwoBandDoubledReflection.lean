module

public import Erdos361.UpperBound.Anchors.A15.DoubledExceptionalWidths
import Erdos361.UpperBound.Rows.Row20.DenseReflection
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict mass bound for the reflected order-eleven support -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared T6 A15

/-- The remaining support at order eleven is bounded by reflecting class 8 and the early part of
class 10 into the late part of class 10. The required first heights follow from the tail in
class 7. -/
theorem two_band_doubled_reflection {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a H : ℝ} {u : ℕ}
    (D : DenseMassData U S P a (921 / 3080) 11 u ({8, 9, 10} : Finset ℕ))
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod 11)) (hH : 0 ≤ H)
    (ha : 27 / 1000 < a) (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (hseven : ProfileTail U S (u : ZMod 11) (7 : ZMod 11) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1) : P (921 / 3080) < 3 / 56 := by
  classical
  have h8 : 8 ∈ ({8, 9, 10} : Finset ℕ) := by decide
  have h9 : 9 ∈ ({8, 9, 10} : Finset ℕ) := by decide
  have h10 : 10 ∈ ({8, 9, 10} : Finset ℕ) := by decide
  have hb' : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = ((1 : ℕ) : ZMod 11) := by
    simpa only [Nat.cast_one] using hb
  have hseven' : ProfileTail U S (u : ZMod 11) ((7 : ℕ) : ZMod 11) H := by
    simpa only [Nat.cast_ofNat] using hseven
  have hf8 := exceptional_tail_repetition_height D hP hu hH hbudget hseven' hb' h8
    (show ((2 : ℕ) * 8 + 7) % 11 = 1 by decide)
  have hf9 := exceptional_tail_repetition_height D hP hu hH hbudget hseven' hb' h9
    (show ((3 : ℕ) * 9 + 7) % 11 = 1 by decide)
  have hf10 := exceptional_tail_repetition_height D hP hu hH hbudget hseven' hb' h10
    (show ((6 : ℕ) * 10 + 7) % 11 = 1 by decide)
  have h8first : (1 / 4 : ℝ) < D.height 8 := by norm_num at hf8 ⊢; linarith only [hf8]
  have h9first : (1 / 10 : ℝ) ≤ D.height 9 := by norm_num at hf9 ⊢; linarith only [hf9]
  have h10first : (1 / 12 : ℝ) < D.height 10 := by norm_num at hf10 ⊢; linarith only [hf10]
  have h9width := width_le_symmetric D hP (by norm_num) (by decide : 0 < 11) (by decide : 2 ≤ 5)
    hu hb' h9 h9first (by decide : ((5 : ℕ) : ZMod 11) * ((9 : ℕ) : ZMod 11) = ((1 : ℕ) : ZMod 11))
  have hm9 : D.mass 9 ≤ (1 / 10 : ℝ) := h9width.trans (by apply max_le <;> norm_num)
  let cut (n : ℕ) : ℕ := ⌊(921 / 3080 : ℝ) * n⌋₊
  let split (n : ℕ) : ℕ := n / 10
  let cls (r n : ℕ) := labelMembers (S n) (cut n) 11 ((u : ZMod 11)⁻¹ * (r : ZMod 11))
  have hcut : Tendsto (fun n => (cut n : ℝ) / n) U (𝓝 (921 / 3080)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hsplit : Tendsto (fun n => (split n : ℝ) / n) U (𝓝 (1 / 10)) := by
    apply tendsto_div_of_abs_sub_le (K := 1) hP.le_atTop
    refine Eventually.of_forall fun n => ?_
    have hlo : (10 : ℝ) * ((n / 10 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 10 * (n / 10) ≤ n by omega)
    have hhi : (n : ℝ) ≤ 10 * ((n / 10 : ℕ) : ℝ) + 10 := by
      exact_mod_cast (show n ≤ 10 * (n / 10) + 10 by omega)
    dsimp [split]
    exact abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩
  have hcount : ∀ᶠ n : ℕ in U, (11 : ℝ) * ((cls 8 n).card : ℝ) / n +
      (11 : ℝ) * ((cls 10 n).card : ℝ) / n ≤ (cut n : ℝ) / n - (split n : ℝ) / n + 99 / n := by
    filter_upwards [hP.omits, hb, hP.le_atTop (eventually_gt_atTop 0),
      hcut.eventually (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 921 / 3080)),
      (D.first_limit 8 h8).eventually (lt_mem_nhds h8first),
      (D.first_limit 10 h10).eventually (lt_mem_nhds h10first),
      D.first_mem_min 8 h8, D.first_mem_min 10 h10] with n hn hnlabel hn₀ hcutn hf8n hf10n hmin8 hmin10
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hcutlo : n ≤ 4 * cut n := by
      have hh := (lt_div_iff₀ hnR).mp hcutn
      exact_mod_cast (show (n : ℝ) ≤ 4 * cut n by linarith only [hh])
    have hcuthi : 10 * cut n ≤ 3 * n := by
      have hh : (cut n : ℝ) ≤ (921 / 3080 : ℝ) * n := Nat.floor_le (by positivity)
      exact_mod_cast (show (10 : ℝ) * cut n ≤ 3 * n by linarith only [hh, hnR])
    have hlow8 (x : ℕ) (hx : x ∈ cls 8 n) : n ≤ 4 * x := by
      have hh := (lt_div_iff₀ hnR).mp hf8n
      have hfirst : (D.first 8 n : ℝ) ≤ x := by exact_mod_cast hmin8.2 x hx
      exact_mod_cast (show (n : ℝ) ≤ 4 * x by linarith only [hh, hfirst])
    have hlow10 (x : ℕ) (hx : x ∈ cls 10 n) : n ≤ 12 * x := by
      have hh := (lt_div_iff₀ hnR).mp hf10n
      have hfirst : (D.first 10 n : ℝ) ≤ x := by exact_mod_cast hmin10.2 x hx
      exact_mod_cast (show (n : ℝ) ≤ 12 * x by linarith only [hh, hfirst])
    have huinv : (u : ZMod 11)⁻¹ = (n : ZMod 11) := by
      apply hu.mul_left_cancel
      rw [ZMod.mul_inv_of_unit _ hu, hnlabel]
    have hres (r x : ℕ) (hx : x ∈ cls r n) : (x : ZMod 11) = (r : ZMod 11) * (n : ZMod 11) := by
      rw [(mem_labelMembers.mp hx).2.2, huinv, mul_comm]
    let E := (cls 10 n).filter (· < split n)
    let R := (cls 10 n).filter (split n ≤ ·)
    have hR (x : ℕ) (hx : x ∈ R) :
        x ∈ S n ∧ split n ≤ x ∧ x ≤ cut n ∧ (x : ZMod 11) = 10 * (n : ZMod 11) := by
      obtain ⟨hxA, hxL⟩ := Finset.mem_filter.mp hx
      have hh := mem_labelMembers.mp hxA
      exact ⟨hh.2.1, hxL, hh.1.2, by simpa only [Nat.cast_ofNat] using hres 10 x hxA⟩
    have h₈cond : (3 : ZMod 11) * (8 * (n : ZMod 11)) + 10 * n = n := by
      calc
        _ = (34 : ZMod 11) * n := by ring
        _ = _ := by rw [show (34 : ZMod 11) = 1 by decide, one_mul]
    have h₁₀cond : (9 : ZMod 11) * (10 * (n : ZMod 11)) + 10 * n = n := by
      calc
        _ = (100 : ZMod 11) * n := by ring
        _ = _ := by rw [show (100 : ZMod 11) = 1 by decide, one_mul]
    have hLH : split n ≤ cut n := by dsimp [split]; omega
    have h₈ := Row20.reflection_charge (L := split n) (H := cut n) (k := 3) (A := cls 8 n) (R := R)
      hn hLH (by decide) (by simpa only [Nat.cast_ofNat] using h₈cond)
      (fun x hx => by
        have hh := mem_labelMembers.mp hx
        have hlow := hlow8 x hx
        dsimp [split]
        exact ⟨hh.2.1, by omega, by omega, by simpa only [Nat.cast_ofNat] using hres 8 x hx⟩) hR
    have h₁₀ := Row20.reflection_charge (L := split n) (H := cut n) (k := 9) (A := E) (R := R)
      hn hLH (by decide) (by simpa only [Nat.cast_ofNat] using h₁₀cond)
      (fun x hx => by
        obtain ⟨hxA, hxL⟩ := Finset.mem_filter.mp hx
        have hh := mem_labelMembers.mp hxA
        have hlow := hlow10 x hxA
        dsimp [split] at hxL ⊢
        exact ⟨hh.2.1, by omega, by omega, by simpa only [Nat.cast_ofNat] using hres 10 x hxA⟩) hR
    have hsplitCard : E.card + R.card = (cls 10 n).card := by
      simpa [E, R, not_lt] using Finset.card_filter_add_card_filter_not (s := cls 10 n) (· < split n)
    have htotal : (11 : ℤ) * ((cls 8 n).card + (cls 10 n).card) ≤ (cut n : ℤ) - split n + 99 := by
      rcases le_total (3 * (cls 8 n).card) (9 * E.card) with h | h
      · push_cast at h₁₀
        omega
      · push_cast at h₈
        omega
    have htotal' : (11 : ℝ) * ((cls 8 n).card + (cls 10 n).card) ≤ (cut n : ℝ) - split n + 99 := by
      exact_mod_cast htotal
    simpa only [add_div, sub_div, mul_add] using div_le_div_of_nonneg_right htotal' hnR.le
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (99 : ℝ)).mono_left hP.le_atTop
  have hpair := le_of_tendsto_of_tendsto ((D.mass_limit 8).add (D.mass_limit 10)) ((hcut.sub hsplit).add herr)
    (by
      filter_upwards [hcount] with n hn
      simpa only [cls, cut, Nat.cast_ofNat] using hn)
  have hzero : D.mass 0 < (921 / 3080 - 27 / 1000 : ℝ) :=
    D.zero_mass.trans_lt (sub_lt_sub_left (lt_min ha (by norm_num)) _)
  have htotal := D.total
  norm_num [Finset.sum_insert] at htotal hpair ⊢
  linarith only [hzero, hm9, htotal, hpair]


end Erdos361.Reciprocal
