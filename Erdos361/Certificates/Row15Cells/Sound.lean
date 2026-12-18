module

public import Erdos361.Certificates.Row15Cells.Checker
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Enum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness of the Row 15 closed-cell checker -/

@[expose] public section

namespace Erdos361.Certificates.Row15Cells

private theorem val_totalRateQ (powers : List ℕ) : ((totalRateQ powers).val : ℝ) = totalRate powers := by
  induction powers with
  | nil => norm_num [totalRateQ, totalRate, NQ.val, NQ.den]
  | cons h hs ih =>
      simp [totalRateQ, totalRate, rho, NQ.val_add]
      exact ih

private theorem oneQ_real : ((NQ.ofNat 1).val : ℝ) = 1 := by
  norm_num [NQ.ofNat, NQ.val, NQ.den]

private theorem val_cutoffA (U : NQ) (j : ℕ) (a : ℝ) :
    (cutoffA U j).val a = (U.val : ℝ) - j * a := by simp [cutoffA]

private theorem val_massA (M : NQ) (powers : List ℕ) (a : ℝ) :
    (massA M powers).val a = (M.val : ℝ) - a * totalRate powers := by
  simp [massA, val_totalRateQ]

private theorem val_leftA (b m : Affine) (d k h : ℕ) (a : ℝ) :
    (leftA b m d k h).val a = leftEnd a (b.val a) (m.val a) d k h := by simp [leftA, leftEnd]

private theorem val_rightA (m : Affine) (d k h : ℕ) (a : ℝ) :
    (rightA m d k h).val a = rightEnd a (m.val a) d k h := by
  simp [rightA, rightEnd, Nat.succ_eq_add_one]

private theorem val_lowerWidthA (m : Affine) (d k h : ℕ) (a : ℝ) :
    (lowerWidthA m d k h).val a = widthLower (m.val a) d k h := by simp [lowerWidthA, widthLower]

private theorem val_spanWidthA (b m : Affine) (d k h : ℕ) (a : ℝ) :
    (spanWidthA b m d k h).val a = widthSpan a (b.val a) (m.val a) d k h := by
  simp [spanWidthA, widthSpan]

private theorem typeCheck_sound {lo hi : NQ} {b m : Affine} {d k : ℕ} {w : TypeGate}
    (h : typeCheck lo hi b m d k w = true) {a : ℝ}
    (hl : (lo.val : ℝ) ≤ a) (hh : a ≤ (hi.val : ℝ)) :
    DonorGate a (b.val a) (m.val a) d k := by
  obtain ⟨hd, hgate⟩ := Bool.and_eq_true_iff.mp h
  have hdvd : d ∣ 60 := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hd)
  cases w with
  | straddle j p =>
      simp only [Bool.and_eq_true, and_assoc, Nat.ble_eq, Nat.beq_eq] at hgate
      obtain ⟨hlen, hdiv, hlo, hhi⟩ := hgate
      have hL := Affine.checkLT_sound hlo hl hh
      have hR := Affine.checkLT_sound hhi hl hh
      simp only [Affine.val_sub, Affine.val_add, Affine.val_nsmul, Affine.val_constant,
        oneQ_real, Affine.val_arg, val_leftA, val_rightA] at hL hR
      exact .straddle j p hdvd hlen (Nat.dvd_of_mod_eq_zero hdiv)
        (by linarith only [hL]) (by linarith only [hR])
  | wideLower j =>
      simp only [Bool.and_eq_true, and_assoc, Nat.ble_eq, Nat.beq_eq] at hgate
      obtain ⟨hlen, hdiv, hw, hlo, hwidth⟩ := hgate
      have hL := Affine.checkLT_sound hlo hl hh
      have hW := Affine.checkLT_sound hwidth hl hh
      simp only [Affine.val_sub, Affine.val_nsmul, Affine.val_constant, oneQ_real,
        Affine.val_arg, val_leftA, val_lowerWidthA] at hL hW
      exact .wideLower j hdvd hlen (Nat.dvd_of_mod_eq_zero hdiv) hw
        (by linarith only [hL]) (by linarith only [hW])
  | wideSpan j =>
      simp only [Bool.and_eq_true, and_assoc, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at hgate
      obtain ⟨hlen, hdiv, hw, hlo, hwidth⟩ := hgate
      have hL := Affine.checkLT_sound hlo hl hh
      have hW := Affine.checkLT_sound hwidth hl hh
      simp only [Affine.val_sub, Affine.val_nsmul, Affine.val_constant, oneQ_real,
        Affine.val_arg, val_leftA, val_spanWidthA] at hL hW
      exact .wideSpan j hdvd hlen (Nat.dvd_of_mod_eq_zero hdiv) hw
        (by linarith only [hL]) (by linarith only [hW])

private theorem typesCheck_sound {lo hi : NQ} {b m : Affine} {limit : ℕ} {rows : List TypeRow}
    (h : typesCheck lo hi b m limit rows = true) {a : ℝ}
    (hl : (lo.val : ℝ) ≤ a) (hh : a ≤ (hi.val : ℝ))
    (d k : ℕ) (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ limit) :
    DonorGate a (b.val a) (m.val a) d k := by
  have hd' := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk' := (Nat.le_mul_of_pos_left k hd).trans hdk
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp h d
    (List.mem_range.mpr (Nat.lt_succ_of_le hd'))) k (List.mem_range.mpr (Nat.lt_succ_of_le hk'))
  have hrange : (Nat.blt 0 d && Nat.blt 0 k && Nat.ble (Nat.mul d k) limit) = true := by
    simp [hd, hk, hdk]
  simp only [hrange, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    and_assoc, Nat.beq_eq] at hrow
  obtain ⟨r, _, hrd, hrk, hcheck⟩ := hrow
  exact typeCheck_sound hcheck hl hh

private theorem windowCheck_sound {lo hi U : NQ} {h i : ℕ}
    (hcheck : windowCheck lo hi U h i = true) {a : ℝ}
    (hl : (lo.val : ℝ) ≤ a) (hh : a ≤ (hi.val : ℝ)) :
    4 ≤ h ∧ h ≤ 20 ∧ 0 ≤ (U.val : ℝ) - i * a ∧
      (h : ℝ) * ((U.val : ℝ) - i * a) ≤ 1 + a := by
  simp only [windowCheck, Bool.and_eq_true, and_assoc, Nat.ble_eq] at hcheck
  obtain ⟨hlo, hhi, ht, hbudget⟩ := hcheck
  have hT := Affine.checkLE_sound ht hl hh
  have hB := Affine.checkLE_sound hbudget hl hh
  simp only [val_cutoffA, Affine.val_add, Affine.val_sub, Affine.val_nsmul,
    Affine.val_constant, oneQ_real, Affine.val_arg] at hT hB
  exact ⟨hlo, hhi, hT, by linarith only [hB]⟩

private theorem checkCell_sound {U M : NQ} {c : Cell} (h : checkCell U M c = true) {a : ℝ}
    (hl : (c.lo.val : ℝ) ≤ a) (hh : a ≤ (c.hi.val : ℝ)) :
    OneWindow U.val M.val a ∨ Donor U.val M.val a := by
  rcases c with ⟨lo, hi, w⟩
  cases w with
  | one j =>
      left
      simp only [checkCell, Bool.and_eq_true, and_assoc, Nat.ble_eq] at h
      obtain ⟨hlen, hj, ha, hm, hclip⟩ := h
      have hA := Affine.checkLE_sound ha hl hh
      have hM := Affine.checkLE_sound hm hl hh
      have hC := Affine.checkLE_sound hclip hl hh
      simp only [Affine.val_sub, Affine.val_divNat, Affine.val_add, Affine.val_mul,
        Affine.val_constant, oneQ_real, Nat.cast_ofNat, Affine.val_arg] at hA hM hC
      refine ⟨j, hlen, hj, by linarith only [hA], ?_⟩
      unfold rho
      rcases le_total 0 ((U.val : ℝ) - (1 + a) / j) with hz | hz
      · rw [max_eq_right hz]
        linarith only [hC]
      · rw [max_eq_left hz, add_zero]
        linarith only [hM]
  | donor powers K rows =>
      right
      simp only [checkCell, Bool.and_eq_true, and_assoc, Nat.ble_eq] at h
      obtain ⟨hcount, hwindows, hb, hm, hK, htypes⟩ := h
      have hwin := List.forall_mem_zipIdx'.mp (List.all_eq_true.mp hwindows)
      refine ⟨powers, hcount, fun i => windowCheck_sound (hwin i.val i.isLt) hl hh, ?_⟩
      have hb' := Affine.checkLE_sound hb hl hh
      have hm' := Affine.checkLT_sound hm hl hh
      have hK' := Affine.checkLT_sound hK hl hh
      simp only [val_cutoffA, val_massA, Affine.val_sub, Affine.val_nsmul, Affine.val_arg,
        Nat.succ_eq_add_one] at hb' hm' hK'
      refine ⟨by linarith only [hb'], hm', K, by linarith only [hK'], ?_⟩
      intro d k hd hk hdk
      simpa only [val_cutoffA, val_massA] using typesCheck_sound htypes hl hh d k hd hk hdk

private theorem chainCheck_sound {U M stop current : NQ} {cells : List Cell}
    (h : chainCheck U M stop current cells = true) {a : ℝ}
    (hl : (current.val : ℝ) ≤ a) (hh : a ≤ (stop.val : ℝ)) :
    OneWindow U.val M.val a ∨ Donor U.val M.val a := by
  induction cells generalizing current with
  | nil => simp [chainCheck] at h
  | cons c cs ih =>
      simp only [chainCheck, Bool.and_eq_true, and_assoc] at h
      obtain ⟨hlo, _, hc, hcs⟩ := h
      have hlo' := Rat.cast_le (K := ℝ) |>.mpr ((NQ.le_iff _ _).mp hlo)
      by_cases ha : a ≤ (c.hi.val : ℝ)
      · exact checkCell_sound hc (hlo'.trans hl) ha
      cases cs with
      | nil =>
          have hstop := Rat.cast_le (K := ℝ) |>.mpr ((NQ.le_iff _ _).mp hcs)
          exact False.elim (ha (hh.trans hstop))
      | cons c' cs => exact ih hcs (le_of_not_ge ha)

private theorem val_rampQ (i : Fin 4) : ((rampQ (lowerQ i)).val : ℝ) = ramp (lower i) := by
  fin_cases i <;> norm_num [rampQ, lowerQ, lower, ramp, NQ.divNat, NQ.tsub, NQ.nsmul,
    NQ.val, NQ.den]

private theorem val_scaleLoQ (i : Fin 4) : ((scaleLoQ i).val : ℝ) = lower i - 1 / 6 := by
  fin_cases i <;> norm_num [scaleLoQ, lowerQ, lower, NQ.tsub, NQ.val, NQ.den]

private theorem val_scaleHiQ (i : Fin 4) : ((scaleHiQ i).val : ℝ) =
    1 / 5 - ramp (lower i) := by
  fin_cases i <;> norm_num [scaleHiQ, rampQ, lowerQ, lower, ramp, NQ.divNat, NQ.tsub,
    NQ.nsmul, NQ.ofFrac, NQ.val, NQ.den]

/-- A passing slab certificate gives a complete cover for its real minimum scales. -/
theorem slabCheck_sound {i : Fin 4} {cells : List Cell} (h : slabCheck i cells = true) {a : ℝ}
    (hl : lower i - 1 / 6 ≤ a) (hh : a ≤ 1 / 5 - ramp (lower i)) :
    OneWindow (upper i) (ramp (lower i)) a ∨ Donor (upper i) (ramp (lower i)) a := by
  have hcover := chainCheck_sound (a := a) h (by rw [val_scaleLoQ]; exact hl)
    (by rw [val_scaleHiQ]; exact hh)
  simpa [upper, val_rampQ] using hcover

end Erdos361.Certificates.Row15Cells
