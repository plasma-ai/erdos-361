module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeNonWord
import Erdos361.UpperBound.Rows.Row25.HighPureRows
import Erdos361.UpperBound.Rows.Row25.UpperRatioPure
import Erdos361.UpperBound.Rows.Row0.GapWord
import Erdos361.UpperBound.Rows.Row25.HighTarget
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pure powers of grouped lower-wedge windows -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row25

open Shared Certificates.Row25High

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem lowerWedge_growth_hit {Y t z β : ℝ} {e h H : ℕ} [NeZero e]
    {B : Finset (ZMod e)} {b : ZMod e} (W : UpperPureWitness a Y t z β h e B b)
    (hcheck : pureForceOK h e B.card H = true) : b ∈ H • B := by
  obtain ⟨hH, hHh, hcredit⟩ := of_decide_eq_true hcheck
  have hr : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, W.zero⟩
  have hmul (k : ℕ) : k * (B.card - 1) + k = k * B.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hr]
  rcases hcredit with hcard | ⟨hEven, hcard⟩
  · let k := H / 2
    let l := H - k
    have hsum : k + l = H := by dsimp [k, l]; omega
    rw [← hsum]
    apply Row0.mem_add_power_of_growth
      (W.growth k (by dsimp [k]; omega) (by dsimp [k]; omega))
      (W.growth l (by dsimp [l, k]; omega) (by dsimp [l, k]; omega)) _ b
    have hk := hmul k
    have hl := hmul l
    rw [← hsum, Nat.add_mul] at hcard
    omega
  · obtain ⟨n, hn, hbn⟩ := W.target
    have hnEven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans hn)
    obtain ⟨j, rfl⟩ := Nat.even_iff.mpr hEven
    have hj : 1 ≤ j := by omega
    by_contra hm
    have hhalf := halfWordZMod e n (j • B) (by rw [← add_nsmul, hbn]; exact hm)
    have hg := W.growth j (by omega) hj
    have hjr := hmul j
    rw [Nat.add_mul] at hcard
    rcases Nat.mod_two_eq_zero_or_one e with hp | hp
    · have := hhalf.2 (Nat.even_iff.mpr hp) hnEven
      omega
    · have := hhalf.1 (Nat.odd_iff.mpr hp)
      omega

/-- Growth or reflection forces the longer word. At orders eight and nine,
one nonzero label can reach the target on its own. -/
def lowerWedgePureHit (h e r H : ℕ) : Bool :=
  pureForceOK h e r H || decide (1 < r ∧ (e = 8 ∧ 5 ≤ H ∨ e = 9 ∧ 6 ≤ H))

private theorem lowerWedgePureHit_sound {Y t z β : ℝ} {e h H : ℕ} [NeZero e]
    {B : Finset (ZMod e)} {b : ZMod e} (W : UpperPureWitness a Y t z β h e B b)
    (hc : lowerWedgePureHit h e B.card H = true) : b ∈ H • B := by
  simp only [lowerWedgePureHit, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with h | ⟨hr, h⟩
  · exact lowerWedge_growth_hit W h
  · exact high_eight_or_nine_hit W.zero hr W.target_gcd.1 W.target_gcd.2 h

def lowerWedgePureRankOK (h e r : ℕ) : Bool :=
  decide (0 < e ∧ ¬ e ∣ 4620 ∧ 1 ≤ r ∧
    h * (r - 1) + 2 + (if h % 2 = 0 then 2 - e % 2 else 0) ≤ e ∧
    (e = 8 ∧ 5 ≤ h ∨ e = 9 ∧ 6 ≤ h → r = 1))

def lowerWedgePureHost (c : Cell) (i p : ℕ) : ℚ :=
  min ((p : ℚ) * c.scaleHi) (c.spanBound i)

def lowerWedgePureOrderOK (c : Cell) (i p h e r : ℕ) (cap : ℚ) : Bool :=
  decide ((r : ℚ) * lowerWedgePureHost c i p ≤ e * cap) ||
    (decide (((r : ℚ) - 1 / 2) * ((p : ℚ) * c.scaleHi) ≤ e * cap) &&
      (List.range' 1 (2 * h)).any (fun H =>
        c.affineOK ⟨H, (H : ℚ) * (((r : ℚ) - 1) * p - i), -(H : ℚ) * e * cap - 1⟩ &&
          lowerWedgePureHit h e r H))

/-- A consecutive group is one window of width p times the least scale.
Small orders contribute their verified cost; the large orders use the rank bound. -/
def lowerWedgePureOK (c : Cell) (i p h : ℕ) (cap : ℚ) : Bool :=
  decide (0 < p ∧ 3 ≤ h) &&
    c.affineOK ⟨-1, (i : ℚ) + p, 0⟩ &&
    c.affineOK ⟨h, -((h : ℚ) * i + p), -1⟩ &&
    decide ((p : ℚ) * c.scaleHi / h ≤ cap ∧
      lowerWedgePureHost c i p * (1 + (pureExtra h : ℚ) / 80) / h ≤ cap) &&
    (List.range 80).all (fun e => (List.range 80).all (fun r =>
      !lowerWedgePureRankOK h e r || lowerWedgePureOrderOK c i p h e r cap))

/-- Soundness of the physical rank checker at the original target. -/
theorem lowerWedge_pure_group (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 0 < a) {c : Cell} (hc : c.Contains s a)
    (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi)
    {i p h : ℕ} {cap : ℚ} (hcheck : lowerWedgePureOK c i p h cap = true) :
    windowMass P ((p : ℝ) * a) (s - (i : ℝ) * a) ≤ (cap : ℝ) := by
  simp only [lowerWedgePureOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨hp, hh⟩, hstart⟩, hfit⟩, hgrow, htail⟩, hsmall⟩ := hcheck
  let Y := (p : ℝ) * a
  let t := s - (i : ℝ) * a
  let z := windowMass P Y t
  have hhi := high_scale_le hc hz₁.le
  have hy := high_groupPeriod hP ha hp
  have hY : 0 < Y := hy.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp)
  have haY : a ≤ Y := by dsimp [Y]; nlinarith only [mul_le_mul_of_nonneg_right hp1 ha.le]
  have hYt : Y ≤ t := by
    have h := Cell.affine_le hstart hc hz₀ hz₁
    push_cast [Affine.val] at h
    dsimp [Y, t]
    linarith only [h]
  have hb : (h : ℝ) * t ≤ 1 + Y := by
    have hb := Cell.affine_le hfit hc hz₀ hz₁
    push_cast [Affine.val] at hb
    dsimp [Y, t]
    nlinarith only [hb]
  have hYmax : Y ≤ (p : ℝ) * c.scaleHi := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg p)
  have hW : min Y (t - a) ≤ (lowerWedgePureHost c i p : ℝ) := by
    rw [lowerWedgePureHost, Rat.cast_min, Rat.cast_mul, Rat.cast_natCast]
    exact min_le_min hYmax (high_span_le hc hz₀ hz₁ i)
  have hW₀ : (0 : ℝ) ≤ lowerWedgePureHost c i p :=
    (le_min hY.le (sub_nonneg.mpr (haY.trans hYt))).trans hW
  have hhR : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hg := Rat.cast_le (K := ℝ).mpr hgrow
  have ht' := Rat.cast_le (K := ℝ).mpr htail
  push_cast at hg ht'
  change z ≤ cap
  by_contra! hbad
  have hz : (1 / (h : ℝ)) * Y < z := by
    rw [one_div_mul_eq_div]
    exact ((div_le_div_of_nonneg_right hYmax hhR.le).trans hg).trans_lt hbad
  obtain ⟨e, B, b, W⟩ := exists_upperPureWitness hP hdiv hy (haY.trans hYt) hYt
    (by omega : 0 < h) (by rw [mul_one_div_cancel hhR.ne']) hb hz
  let _ : NeZero e := ⟨W.order_pos.ne'⟩
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr W.order_pos
  have hr : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, W.zero⟩
  have hm : (cap : ℝ) * e < z * e := mul_lt_mul_of_pos_right hbad heR
  have hpack := W.packing.trans (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg B.card))
  have hcredit : h * (B.card - 1) + 2 + (if h % 2 = 0 then 2 - e % 2 else 0) ≤ e := by
    split
    · exact W.rank_even (Nat.even_iff.mpr ‹h % 2 = 0›)
    · simpa using W.rank
  rcases lt_or_ge e 80 with he | he
  swap
  · have hid : h * (B.card - 1) + h = h * B.card := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hr]
    have hmod := Nat.mod_lt e (by decide : 0 < 2)
    have hbound : h * B.card ≤ e + pureExtra h := by
      unfold pureExtra
      split_ifs at hcredit ⊢ <;> omega
    have hboundR : (h : ℝ) * B.card ≤ e + pureExtra h := by exact_mod_cast hbound
    have he' : (80 : ℝ) ≤ e := by exact_mod_cast he
    have hmul := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) (pureExtra h))
    have hr' : (B.card : ℝ) ≤ (e : ℝ) * ((1 + (pureExtra h : ℝ) / 80) / h) := by
      rw [← mul_div_assoc, le_div_iff₀ hhR]
      nlinarith only [hboundR, hmul]
    have hrate := mul_le_mul_of_nonneg_right hr' hW₀
    have ht'' : (1 + (pureExtra h : ℝ) / 80) / h * (lowerWedgePureHost c i p : ℝ) ≤ cap := by
      rw [div_mul_eq_mul_div, mul_comm (1 + (pureExtra h : ℝ) / 80)]
      exact ht'
    nlinarith only [hpack, hm, hrate, mul_le_mul_of_nonneg_left ht'' heR.le]
  have hrlt : B.card < 80 := by
    have := W.rank
    have := Nat.le_mul_of_pos_left (B.card - 1) (by omega : 0 < h)
    omega
  have hR : lowerWedgePureRankOK h e B.card = true := by
    apply decide_eq_true
    refine ⟨W.order_pos, W.order_omits, hr, hcredit, fun hsmall => ?_⟩
    by_contra hne
    exact W.omits (high_eight_or_nine_hit W.zero (by omega) W.target_gcd.1 W.target_gcd.2 hsmall)
  have hcase := hsmall e (List.mem_range.mpr he) B.card (List.mem_range.mpr hrlt)
  simp only [hR, Bool.not_true, Bool.false_or, lowerWedgePureOrderOK, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hcase
  rcases hcase with h | ⟨hgap, H, hH, honset, hhit⟩
  · have hc' := Rat.cast_le (K := ℝ).mpr h
    push_cast at hc'
    linarith only [hpack, hm, hc']
  · have hH' : 0 < H := (List.mem_range'_1.mp hH).1
    have hHR : (0 : ℝ) < H := Nat.cast_pos.mpr hH'
    have hg' := Rat.cast_le (K := ℝ).mpr hgap
    push_cast at hg'
    have hrR : (1 : ℝ) ≤ B.card := by exact_mod_cast hr
    have hholes : (B.card : ℝ) * Y - e * z < Y / 2 := by
      nlinarith only [hg', hm, mul_le_mul_of_nonneg_left hYmax (show 0 ≤ (B.card : ℝ) - 1 / 2 by linarith)]
    have hit := W.forced H hH' (lowerWedgePureHit_sound W hhit) hholes
    have hgate := Cell.affine_le honset hc hz₀ hz₁
    push_cast [Affine.val] at hgate
    change 1 ≤ (H : ℝ) * (t - Y + ((B.card : ℝ) * Y - e * z)) at hit
    dsimp [t, Y] at hit
    nlinarith only [hit, hgate, mul_lt_mul_of_pos_left hm hHR]

end Erdos361.Row25
