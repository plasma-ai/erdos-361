module

public import Erdos361.Certificates.Row24UpperPacking.Cells
public import Erdos361.Certificates.Row24UpperPacking.GeometrySound
import Erdos361.Certificates.Row24UpperPacking.CornerCapsSound
import Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Erdos361.Exact.FinalPackingBranchesSpan
public import Erdos361.Exact.FinalPackingUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The step-two parity exclusion at equality

The three support tests have slack on every parity cell. The fourth
block then covers the shell in one parity. Its half-density exceeds
the mass allowed by the anchor at 4/9.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24UpperPacking
open Certificates.Row24Signed (Form least cutoff)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private def parityCheck (c : Cell) : Bool :=
  !c.parity || (decide (c.s₀ < c.s₁) && c.cornersOK c.trimSign &&
    c.parityRows.all c.cornersOK && (c.parityRows.take 3).all fun f =>
      c.cornersOK (f.sub (.const (1 / 100000000))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cells_parity : cells.all parityCheck = true := by
  decide +kernel

/-- Interpolate the strict support tests and both shell bounds at the same point. -/
private theorem parity_gates {c : Cell} (hc : c ∈ cells) (hbox : c.Contains a s)
    (hpar : c.parity = true) :
    let B := (5 * s - 1) / 11
    let g := B - (24 * s - 7) / 33
    let p := (16 * B - 15 * a - 12 * packingTrim s a) / 13
    (1 - 9 * a - 7 * g) / 18 < B - a ∧ 5 * (s - 4 * a) / 27 < B - a ∧
      2 * (s - 4 * a) / 15 < B - a ∧ (1 + 4 * a - 16 * p) / 3 ≤ s ∧
      4 / 9 ≤ 4 * a + 8 * p + 2 * g := by
  have h := List.all_eq_true.mp cells_parity c hc
  simp only [parityCheck, hpar, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hsign⟩, hw⟩, ht⟩ := h
  have hstrict (f : Form) (hf : f ∈ c.parityRows.take 3) : 0 < f.val (packingPoint a s 0) := by
    have h := corners_sound hbox hs (List.all_eq_true.mp ht f hf)
    rw [Form.val_sub, Form.val_const] at h
    push_cast at h
    linarith
  have hweak (f : Form) (hf : f ∈ c.parityRows) : 0 ≤ f.val (packingPoint a s 0) :=
    corners_sound hbox hs (List.all_eq_true.mp hw f hf)
  have htrim : c.trim.val (packingPoint a s 0) = packingTrim s a := by
    have h := corners_sound hbox hs hsign
    cases hc : c.zeroTrim
    · norm_num [Cell.trimSign, hc, trimRaw, packingPoint] at h
      have h' : 0 ≤ 3 * s - 1 - 3 * a := by linarith
      simp [Cell.trim, hc, trimRaw, packingPoint, packingTrim, max_eq_right h']
      ring
    · norm_num [Cell.trimSign, hc, trimRaw, packingPoint] at h
      have h' : 3 * s - 1 - 3 * a ≤ 0 := by linarith
      simp [Cell.trim, hc, packingPoint, packingTrim, max_eq_left h']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hstrict (floor.sub
        ((((Form.const 1).sub (least.smul 9)).sub (gap.smul 7)).smul (1 / 18)))
      (by simp [Cell.parityRows])
    simp only [floor, Form.val_sub, Form.val_const, Form.val_smul, gap_val,
      Certificates.Row24Signed.val_least, Certificates.Row24Signed.val_ramp] at h
    norm_num [packingPoint] at h
    linarith
  · have h := hstrict (floor.sub (span.smul (5 / 27))) (by simp [Cell.parityRows])
    norm_num [floor, span, packingPoint] at h
    linarith
  · have h := hstrict (floor.sub (span.smul (2 / 15))) (by simp [Cell.parityRows])
    norm_num [floor, span, packingPoint] at h
    linarith
  · have h := hweak (cutoff.sub ((((Form.const 1).add (least.smul 4)).sub
        (c.star.smul 16)).smul (1 / 3))) (by simp [Cell.parityRows])
    simp only [Cell.star, Form.val_sub, Form.val_add, Form.val_smul, Form.val_const,
      Certificates.Row24Signed.val_cutoff, Certificates.Row24Signed.val_least,
      Certificates.Row24Signed.val_ramp, htrim] at h
    norm_num [packingPoint] at h
    linarith
  · have h := hweak ((((least.smul 4).add (c.star.smul 8)).add (gap.smul 2)).sub (.const (4 / 9)))
      (by simp [Cell.parityRows])
    simp only [Cell.star, Form.val_sub, Form.val_add, Form.val_smul, Form.val_const,
      Certificates.Row24Signed.val_least, Certificates.Row24Signed.val_ramp, gap_val, htrim] at h
    norm_num [packingPoint] at h
    linarith

/-- A step-two donor of parameter one cannot attain equality in a parity cell. -/
theorem final_packing_parity (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9)
    (haβ : a ≤ (24 * s - 7) / 33) (haMax : a ≤ 27 / 250)
    (heq : P s = (5 * s - 1) / 11) (habove : AboveX7 a s)
    (D : UpperPackingDonor U S P a s)
    (R : UpperPackingReports U S P a s ((5 * s - 1) / 11) ((24 * s - 7) / 33))
    (hd : D.step = 2) (hk : D.parameter = 1)
    {c : Cell} (hc : c ∈ cells) (hbox : c.Contains a s) (hpar : c.parity = true) : False := by
  obtain ⟨heven, htriple, hfive, hL, hR⟩ := parity_gates hc hbox hpar
  obtain ⟨ha, hflat, hp, -⟩ := final_packing_upper_floor hP h420 hs₀ hs₁ haβ heq habove
  have ha₀ : 0 ≤ a := by linarith
  have hgap := final_packing_span D hP ha₀ haβ (by linarith) hp hflat
  rw [hd, Nat.cast_ofNat] at hgap
  have h₉ : 9 * a + (s - 4 * a) < 1 := by linarith only [haMax, hs₁]
  have h₈ : 8 * a + (s - 4 * a) < 1 := by linarith only [haMax, hs₁]
  by_cases hzero : D.label = 0
  · exact D.stepTwo_even_false hP h420 hd hk hzero hgap h₉ le_rfl (heven.trans_le hp)
  have hd₁ := D.stepTwo_odd_triple_zero hP hd hzero ha₀ (htriple.trans_le hp) le_rfl R.support₁
  have hd₂ := D.stepTwo_odd_triple_zero hP hd hzero ha₀ (htriple.trans_le hp) le_rfl R.support₂
  have hf : R.upper = a := by
    rcases R.supportUpper with h | ⟨e, j, he, hRank, hSupport⟩
    · exact h
    · exact (D.stepTwo_odd_five_false hP hd hzero ha₀ (hfive.trans_le hp) le_rfl
        he hRank hSupport).elim
  have hpstar : (16 * ((5 * s - 1) / 11) - 15 * a - 12 * packingTrim s a) / 13 ≤
      P (s - 3 * a) := by
    linarith only [heq, R.unsaturated hd₁ hd₂ hf]
  -- A half-full shell costs strictly more than the remaining mass at the anchor.
  have hx := T7.eventually_pos_leastPositive hP.toIsProfile (show 0 < P s by linarith)
  have hanchor := upperPacking_fourNinths hP (h420.and hx) ha₀ (by linarith)
  exact D.stepTwo_shell_false hP h420 hd hk (B := 1 / 9 - (4 / 9 - s) / 2)
    (by linarith) hs₁.le (by linarith) hanchor hgap h₈ hpstar hL hR (by linarith)

end Erdos361.Reciprocal
