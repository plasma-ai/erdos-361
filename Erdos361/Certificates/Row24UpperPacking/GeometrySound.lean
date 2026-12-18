module

public import Erdos361.Certificates.Row24UpperPacking.Geometry
public import Erdos361.Certificates.Row24UpperPacking.EndpointsSound
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.Row24UpperPacking.CornerCapsSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The physical gates of each checked upper packing trapezoid -/

@[expose] public section

open Filter

namespace Erdos361.Certificates.Row24UpperPacking

open Row24Signed (Form least cutoff ramp)
open Row24

private theorem shape_sound {c : Cell} {a s : ℝ} (hbox : c.Contains a s)
    (h : c.checkGeometry = true) :
    s ≤ 4 / 9 ∧ 0 < c.divisor ∧ c.divisor ≤ 9 ∧ ∀ f ∈ c.geometryRows, 0 ≤ f.val (packingPoint a s 0) := by
  simp only [Cell.checkGeometry, Bool.and_eq_true] at h
  obtain ⟨hshape, hgates⟩ := h
  simp only [Cell.shapeOK, decide_eq_true_eq] at hshape
  have hright : s ≤ (c.s₁ : ℝ) := by
    have h := hbox ((Form.const c.s₁).sub cutoff) (by simp [Cell.trapezoidRows])
    simpa [packingPoint, sub_nonneg] using h
  have hs' : (c.s₁ : ℝ) ≤ 4 / 9 := by
    simpa using (Rat.cast_le (K := ℝ).mpr hshape.2.2.1)
  have hm : 0 < c.divisor ∧ c.divisor ≤ 9 := by
    rcases hshape.2.2.2.2.2.2 with hh | hh <;> omega
  exact ⟨hright.trans hs', hm.1, hm.2,
    fun f hf => corners_sound hbox hshape.2.1 (List.all_eq_true.mp hgates f hf)⟩

private theorem orderEight_sound {t : Form} {a s v : ℝ}
    (ht : t.val (packingPoint a s 0) = v) (h : ∀ f ∈ orderEightRows t, 0 ≤ f.val (packingPoint a s 0)) :
    (v - a) / 8 + 2 * (max (v - 1 / 4) (1 / 4 - a) / 8) + s - v ≤ (5 * s - 1) / 11 := by
  let base := ((ramp.sub cutoff).add t).sub ((t.sub least).smul (1 / 8))
  have h₁ := h (base.sub ((t.sub (.const (1 / 4))).smul (1 / 4))) (by simp [orderEightRows, base])
  have h₂ := h (base.sub (((Form.const (1 / 4)).sub least).smul (1 / 4))) (by simp [orderEightRows, base])
  simp only [base, Row24Signed.Form.val_sub, Row24Signed.Form.val_add, Row24Signed.Form.val_smul,
    Row24Signed.val_ramp, Row24Signed.val_cutoff, Row24Signed.val_least, Row24Signed.Form.val_const,
    ht] at h₁ h₂
  norm_num [packingPoint] at h₁ h₂
  rcases le_total (v - 1 / 4) (1 / 4 - a) with hh | hh
  · rw [max_eq_right hh]
    linarith
  · rw [max_eq_left hh]
    linarith

/-- One upper-band trapezoid closes from its rational geometry and reduced score checks. -/
theorem profile_le_upperPacking_cell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : Erdos361.StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    {c : Cell} {ws : List Proof} (hgeom : c.checkGeometry = true)
    (hcert : c.checkReduced ws = true) (hbox : c.Contains a s) : P s ≤ (5 * s - 1) / 11 := by
  obtain ⟨hs₁, hm, hm₉, hgeomRows⟩ := shape_sound hbox hgeom
  have hs₀ : 61 / 140 ≤ s := by
    have h := hgeomRows (cutoff.sub (.const (61 / 140))) (by simp [Cell.geometryRows])
    norm_num [packingPoint] at h
    linarith
  have ha₀ : 99 / 1000 ≤ a := by
    have h := hgeomRows (least.sub (.const (99 / 1000))) (by simp [Cell.geometryRows])
    norm_num [packingPoint] at h
    linarith
  have ha₁ : a ≤ 27 / 250 := by
    have h := hgeomRows ((Form.const (27 / 250)).sub least) (by simp [Cell.geometryRows])
    norm_num [packingPoint] at h
    linarith
  have haβ : a ≤ (24 * s - 7) / 33 := by
    have h := hgeomRows (beta.sub least) (by simp [Cell.geometryRows])
    rw [Row24Signed.Form.val_sub, Row24Signed.val_least] at h
    norm_num [beta, Form.val, packingPoint] at h
    linarith
  have htrim : if c.zeroTrim then 3 * s - 1 - 3 * a ≤ 0 else 0 ≤ 3 * s - 1 - 3 * a := by
    have h := hgeomRows c.trimSign (by simp [Cell.geometryRows])
    cases hc : c.zeroTrim <;>
      norm_num [Cell.trimSign, hc, trimRaw, packingPoint] at h ⊢ <;> linarith
  have htrimVal : c.trim.val (packingPoint a s 0) = packingTrim s a := by
    cases hc : c.zeroTrim
    · simp only [hc, Bool.false_eq_true, ite_false] at htrim
      simp [Cell.trim, hc, trimRaw, packingPoint, packingTrim, max_eq_right htrim]
      ring
    · simp only [hc, ite_true] at htrim
      simp [Cell.trim, hc, packingTrim, max_eq_left htrim]
  have hbudget : 5 * s - 11 * a ≤ 1 + a := by
    have h := hgeomRows (((Form.const 1).add (least.smul 12)).sub (cutoff.smul 5))
      (by simp [Cell.geometryRows])
    norm_num [packingPoint] at h
    linarith
  have hW : 0 ≤ s - 4 * a := by linarith
  have hW₈ : (s - 4 * a) / 8 ≤ (5 * s - 1) / 11 - a := by linarith
  have hWg : 0 ≤ s - 4 * a - ((5 * s - 1) / 11 - (24 * s - 7) / 33) := by linarith
  have hε₀ : 0 ≤ packingTrim s a := le_max_left _ _
  have hε : packingTrim s a ≤ 1 / 25 := max_le (by norm_num) (by linarith)
  have t₀ := orderEight_sound (t := cutoff.sub c.trim) (a := a) (s := s)
    (show (cutoff.sub c.trim).val (packingPoint a s 0) = s - packingTrim s a by
      rw [Row24Signed.Form.val_sub, htrimVal, Row24Signed.val_cutoff]
      rfl)
    (fun f hf => hgeomRows f (by
      simp only [Cell.geometryRows, List.mem_append, hf, true_or, or_true]))
  have t₁ := orderEight_sound (t := cutoff.sub (c.trim.smul (1 / 2))) (a := a) (s := s)
    (show (cutoff.sub (c.trim.smul (1 / 2))).val (packingPoint a s 0) = s - packingTrim s a / 2 by
      rw [Row24Signed.Form.val_sub, Row24Signed.Form.val_smul, htrimVal, Row24Signed.val_cutoff]
      change s - ((1 / 2 : ℚ) : ℝ) * packingTrim s a = s - packingTrim s a / 2
      push_cast
      ring)
    (fun f hf => hgeomRows f (by
      simp only [Cell.geometryRows, List.mem_append, hf, true_or, or_true]))
  have G : UpperPackingGates s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) := by
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, haβ, by linarith,
      by linarith, hbudget, hW₈, upperPacking_largeGate hs₀ hs₁ ha₀ hW hW₈, ?_, ?_⟩
    · intro t ht
      rcases ht with rfl | rfl <;> apply le_max_of_le_left <;> linarith
    · intro t ht
      rcases ht with rfl | rfl
      · exact t₀
      · exact t₁
  have hpar (hc : c.parity = true) (f : Form) (hf : f ∈ c.parityRows) :
      0 ≤ f.val (packingPoint a s 0) :=
    hgeomRows f (by simp [Cell.geometryRows, hc, hf])
  have O : UpperPackingModeGates s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) c.parity c.unitSurplus := by
    constructor
    · intro hc
      have h := hpar hc (floor.sub ((((Form.const 1).sub (least.smul 9)).sub (gap.smul 7)).smul (1 / 18)))
        (by simp [Cell.parityRows])
      norm_num [floor, gap, beta, Form.val, packingPoint] at h
      linarith
    · intro hc
      have h := hpar hc (floor.sub (span.smul (5 / 27))) (by simp [Cell.parityRows])
      norm_num [floor, span, packingPoint] at h
      linarith
    · intro hc
      have h := hpar hc (floor.sub (span.smul (2 / 15))) (by simp [Cell.parityRows])
      norm_num [floor, span, packingPoint] at h
      linarith
    · intro hc
      have h := hpar hc (cutoff.sub ((((Form.const 1).add (least.smul 4)).sub (c.star.smul 16)).smul (1 / 3)))
        (by simp [Cell.parityRows])
      simp only [Cell.star, Row24Signed.Form.val_sub, Row24Signed.Form.val_add,
        Row24Signed.Form.val_smul, Row24Signed.Form.val_const, Row24Signed.val_cutoff,
        Row24Signed.val_least, Row24Signed.val_ramp, htrimVal] at h
      norm_num [packingPoint] at h
      linarith
    · intro hc
      have h := hpar hc ((((least.smul 4).add (c.star.smul 8)).add (gap.smul 2)).sub (.const (4 / 9)))
        (by simp [Cell.parityRows])
      simp only [Cell.star, Row24Signed.Form.val_sub, Row24Signed.Form.val_add,
        Row24Signed.Form.val_smul, Row24Signed.Form.val_const, Row24Signed.val_least,
        Row24Signed.val_ramp, gap_val, htrimVal] at h
      norm_num [packingPoint] at h
      linarith
    · intro hc
      have h := hgeomRows unitWidthRow (by simp [Cell.geometryRows, hc])
      norm_num [unitWidthRow, floor, packingPoint] at h
      linarith
  have hW26 : a + (max 0 (4 * s - 1 - 7 * a) / 2 + (s - 4 * a)) / c.divisor ≤ (5 * s - 1) / 11 := by
    rcases le_total 0 (4 * s - 1 - 7 * a) with h | h
    · rw [max_eq_right h]
      have hw := hgeomRows (floor.sub ((span.add (w26Raw.smul (1 / 2))).smul (1 / c.divisor)))
        (by simp [Cell.geometryRows])
      norm_num [floor, span, w26Raw, packingPoint, Rat.cast_div, Rat.cast_natCast, div_eq_inv_mul] at hw ⊢
      linarith
    · rw [max_eq_left h]
      have hw := hgeomRows (floor.sub (span.smul (1 / c.divisor))) (by simp [Cell.geometryRows])
      norm_num [floor, span, packingPoint, Rat.cast_div, Rat.cast_natCast, div_eq_inv_mul] at hw ⊢
      linarith
  have horder : W26OrderBound U S s a c.divisor := by
    intro e b A T he
    intros
    omega
  have h₉₃ : 1 < 9 * a + 27 * ((5 * s - 1) / 11 - a) := by
    by_contra! h
    have heq : s = 4 / 9 := le_antisymm hs₁ (by linarith)
    rw [heq] at h
    linarith
  refine profile_le_upperPacking_options hP hclass hs₀ hs₁ (by linarith) G O hm horder
    (by linarith) (by linarith) hW26 (by linarith) (by linarith) h₉₃
    (by linarith) (by linarith) ?_
  intro u b d f hu hb hd hf
  exact score_of_reduced_check hcert hbox htrim (by linarith) hWg (by linarith) hu hb hd hf

end Erdos361.Certificates.Row24UpperPacking
