module

public import Erdos361.Certificates.Row23Windows.Checker
public import Erdos361.UpperBound.Rows.T7.WindowLev
import Erdos361.Certificates.T7Windows.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Real interpretation of the Row 23 corner checks -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

open T7Windows.Kernel

noncomputable def top (w : Witness) (s a : ℝ) : ℝ :=
  if w.layout = .unshifted then s else
    let budget := if w.tailBudget then 23 / 50 + 3 * a / 2 else (1 + a) / 2
    (budget + (w.last : ℝ) * a) / 2

noncomputable def shell (w : Witness) (s a τ : ℝ) : ℝ :=
  match w.layout with
  | .unshifted => 0
  | .length => max 0 (s - τ)
  | .half => a / 2

noncomputable def rate (claim : Claim) (w : Witness) : ℝ :=
  match claim with
  | .five => 3 / 11 * ((w.last : ℝ) + 1) - (if w.layout = .unshifted then 1 / 143 else 0)
  | .seven => 1 / 4 * ((w.last : ℝ) + 1)

noncomputable def prefixCost (w : Witness) (a t : ℝ) : ℝ :=
  if w.sitePrefix then max 0 (t - a) else T7.windowLev t

noncomputable def cost (claim : Claim) (w : Witness) (s a τ : ℝ) : ℝ :=
  shell w s a τ + rate claim w * a + prefixCost w a (τ - ((w.last : ℝ) + 1) * a)

private theorem le_real {x y : NQ} (h : NQ.le x y = true) : (x.val : ℝ) ≤ y.val :=
  Rat.cast_le.mpr ((NQ.le_iff _ _).mp h)

private theorem topQ_val (w : Witness) (s a : NQ) :
    ((topQ w s a).val : ℝ) = top w s.val a.val := by
  unfold topQ top
  split_ifs <;> simp only [NQ.val_divNat, NQ.val_add, NQ.val_nsmul, NQ.val_ofNat,
    Rat.cast_natCast, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Nat.cast_ofNat]
  all_goals norm_num [NQ.val, NQ.den]

private theorem shellQ_val (w : Witness) (s a τ : NQ) :
    ((shellQ w s a τ).val : ℝ) = shell w s.val a.val τ.val := by
  unfold shellQ shell
  cases w.layout <;> simp only [NQ.val_ofNat, NQ.val_tsub, NQ.val_divNat,
    Rat.cast_div, Rat.cast_max, Rat.cast_sub, Rat.cast_zero, Rat.cast_ofNat,
    Nat.cast_ofNat, Nat.cast_zero, max_comm]

private theorem rateQ_val (claim : Claim) (w : Witness) :
    ((rateQ claim w).val : ℝ) = rate claim w := by
  cases claim
  · by_cases hw : w.layout = .unshifted
    · simp only [rateQ, rate, hw, ite_eq_left, NQ.val_tsub, NQ.val_nsmul,
        Rat.cast_mul, Rat.cast_max, Rat.cast_sub, Rat.cast_zero, Nat.cast_add, Nat.cast_one]
      norm_num [NQ.val, NQ.den]
      have hnonneg : 0 ≤ ((w.last : ℝ) + 1) * (3 / 11) - 1 / 143 := by
        linarith only [show (0 : ℝ) ≤ (w.last : ℝ) from Nat.cast_nonneg _]
      rw [max_eq_left hnonneg]
      ring
    · simp only [rateQ, rate, hw, ite_false, sub_zero, NQ.val_nsmul,
        Rat.cast_mul, Nat.cast_add, Nat.cast_one]
      norm_num [NQ.val, NQ.den]
      ring
  · simp only [rateQ, rate, NQ.val_divNat, NQ.val_ofNat, Rat.cast_div,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    push_cast
    ring

private theorem levQZero_val {h : NQ} (hindex : NQ.lt (NQ.ofNat 0) h = true → levIndexOK h (NQ.ofNat 1) = true) :
    ((levQZero h).val : ℝ) = T7.windowLev h.val := by
  have hpos : NQ.lt (NQ.ofNat 0) h = true ↔ (0 : ℝ) < h.val := by
    rw [NQ.lt_iff, NQ.val_ofNat, Nat.cast_zero]
    exact Rat.cast_pos.symm
  by_cases hh : NQ.lt (NQ.ofNat 0) h = true
  · have hx := hpos.mp hh
    simp only [levQZero, ite_eq_left hh, T7.windowLev, ite_eq_left hx, NQ.val_max, NQ.val_divNat,
      Rat.cast_max, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]
    rw [T7Windows.val_levQ hx (hindex hh), NQ.val_ofNat, Rat.cast_natCast, Nat.cast_one]
  · have hx : (h.val : ℝ) ≤ 0 := le_of_not_gt (fun h => hh (hpos.mpr h))
    rw [levQZero, ite_eq_right hh, T7.windowLev_of_nonpos hx, NQ.val_ofNat, Rat.cast_natCast, Nat.cast_zero]

private theorem windowLev_max_zero (t : ℝ) : T7.windowLev (max t 0) = T7.windowLev t := by
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, T7.windowLev_of_nonpos ht, T7.windowLev_of_nonpos le_rfl]
  · rw [max_eq_left ht]

private theorem prefixQ_val {w : Witness} {a τ : NQ} (h : prefixOK w a τ = true) :
    ((prefixQ w a τ).val : ℝ) = prefixCost w a.val ((τ.val : ℝ) - ((w.last : ℝ) + 1) * a.val) := by
  by_cases hw : w.sitePrefix = true
  · simp only [prefixQ, prefixCost, ite_eq_left hw, NQ.val_tsub, NQ.val_nsmul, Rat.cast_max, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_zero, Nat.cast_add, Nat.cast_ofNat]
    rw [max_comm]
    congr 1
    push_cast
    ring
  · let h0 := NQ.tsub τ (NQ.nsmul (w.last + 1) a)
    have hindex (hp : NQ.lt (NQ.ofNat 0) h0 = true) : levIndexOK h0 (NQ.ofNat 1) = true := by
      have hw' : w.sitePrefix = false := Bool.eq_false_of_not_eq_true hw
      simpa [prefixOK, hw', h0, hp] using h
    have he : (h0.val : ℝ) = max ((τ.val : ℝ) - ((w.last : ℝ) + 1) * a.val) 0 := by
      simp [h0, NQ.val_tsub, NQ.val_nsmul]
    rw [prefixQ, ite_eq_right hw, prefixCost, ite_eq_right hw]
    change ((levQZero h0).val : ℝ) = _
    rw [levQZero_val hindex, he, windowLev_max_zero]

private theorem costQ_val {claim : Claim} {w : Witness} {s a τ : NQ} (h : prefixOK w a τ = true) :
    ((costQ claim w s a τ).val : ℝ) = cost claim w s.val a.val τ.val := by
  simp only [costQ, cost, NQ.val_add, NQ.val_mul, Rat.cast_add, Rat.cast_mul,
    shellQ_val, rateQ_val, prefixQ_val h]

/-- Physical budgets and the affine-plus-convex bound on one rectangle. -/
structure Gates (claim : Claim) (w : Witness) (s a : ℝ) : Prop where
  bottom : 0 ≤ top w s a - (w.last : ℝ) * a
  scope : top w s a ≤ s + a
  budget : 2 * (2 * top w s a - (w.last : ℝ) * a) ≤ 1 + a
  tail : claim = .seven → 2 * top w s a - (w.last : ℝ) * a - 3 * a / 2 ≤ 23 / 50
  shell : w.layout = .half → s - a ≤ top w s a
  cost : cost claim w s a (top w s a) ≤ (5 * s - 1) / 11

/-- The exact rational check proves the real comparison at its corner. -/
theorem corner_sound {claim : Claim} {w : Witness} {s a : NQ} (h : cornerOK claim w s a = true) :
    Gates claim w s.val a.val := by
  simp only [cornerOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hbot, hscope⟩, hbud⟩, htail⟩, hshell⟩, hpre⟩, hcost⟩ := h
  have hbot' := le_real hbot
  have hscope' := le_real hscope
  have hbud' := le_real hbud
  have hcost' := le_real hcost
  simp only [topQ_val, NQ.val_nsmul, NQ.val_add, NQ.val_ofNat, Rat.cast_mul, Rat.cast_add,
    Rat.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, costQ_val hpre]
    at hbot' hscope' hbud' hcost'
  norm_num only [Rat.cast_ofNat, Rat.cast_one] at hbud' hcost'
  refine ⟨by linarith only [hbot'], hscope', by linarith only [hbud'], ?_, ?_, by linarith only [hcost']⟩
  · intro hc
    rw [ite_eq_left hc] at htail
    have h := le_real htail
    simp only [topQ_val, NQ.val_nsmul, NQ.val_add, Rat.cast_mul, Rat.cast_add,
      Rat.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h
    norm_num [NQ.val, NQ.den] at h ⊢
    linarith only [h]
  · intro hw
    rw [ite_eq_left hw] at hshell
    have h := le_real hshell
    simp only [topQ_val, NQ.val_add, Rat.cast_add] at h
    linarith only [h]

end Erdos361.Certificates.Row23Windows
