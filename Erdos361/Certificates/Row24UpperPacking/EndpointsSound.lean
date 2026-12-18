module

public import Erdos361.Certificates.Row24UpperPacking.Endpoints
public import Erdos361.Certificates.Row24UpperPacking.ReducedSound
import Erdos361.Certificates.Row24UpperPacking.CornerCapsSound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Soundness of mass-endpoint checks for the upper-band score -/

@[expose] public section

namespace Erdos361.Certificates.Row24UpperPacking

open Row24Signed (Form)
open Row24 (UpperPackingBranch UpperPackingDeficit UpperPackingArm packingTrimCost)

private theorem atMass_val (g cap : Form) (a s : ℝ) :
    (atMass g cap).val (packingPoint a s 0) =
      g.val (packingPoint a s (cap.val (packingPoint a s 0))) := by
  simp only [atMass, Row24Signed.Form.val_add, Row24Signed.Form.val_sub,
    Row24Signed.Form.val_smul, Row24Signed.val_mass]
  simp [Form.val, packingPoint]
  ring

private theorem endpoint_val (g : Form) (a s u : ℝ) (h : g.cp ≠ 0) :
    (g.cp : ℝ) * (u - (massEndpoint g).val (packingPoint a s 0)) = g.val (packingPoint a s u) := by
  have hc : (g.cp : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [massEndpoint, Row24Signed.Form.val_sub, Row24Signed.Form.val_smul,
    Row24Signed.val_mass, Rat.cast_div, Rat.cast_one]
  dsimp [Form.val, packingPoint]
  field_simp [hc]
  ring

private theorem Program.endpoints_sound {p : Program} {c : Cell} {a s u : ℝ}
    (hcheck : p.endpointsOK c = true) (hbox : c.Contains a s) (hs : c.s₀ < c.s₁)
    (hu : (5 * s - 1) / 11 - a < u)
    (hrows : ∀ g ∈ p.constraints, 0 ≤ g.val (packingPoint a s u)) :
    0 ≤ p.goal.val (packingPoint a s u) := by
  obtain ⟨row, hrow, h⟩ := List.any_eq_true.mp hcheck
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hr := hrows row hrow
  rcases h with ⟨⟨hpos, hmono⟩, hbound⟩ | ⟨hneg, hupper⟩
  · have hev := endpoint_val row a s u hpos.ne'
    have hp : (0 : ℝ) < row.cp := by exact_mod_cast hpos
    have hge := nonneg_of_mul_nonneg_right (show 0 ≤ (row.cp : ℝ) *
      (u - (massEndpoint row).val (packingPoint a s 0)) by rwa [hev]) hp
    have hm : (0 : ℝ) ≤ p.goal.cp := by exact_mod_cast hmono
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hge) hm
    have hcorner := corners_sound hbox hs hbound
    rw [atMass_val] at hcorner
    dsimp [Form.val, packingPoint] at hmul hcorner ⊢
    linarith
  · have hev := endpoint_val row a s u hneg.ne
    have hn : (row.cp : ℝ) < 0 := by exact_mod_cast hneg
    have hle : u ≤ (massEndpoint row).val (packingPoint a s 0) := by
      by_contra! hbad
      have hbad' := mul_neg_of_neg_of_pos hn (sub_pos.mpr hbad)
      rw [hev] at hbad'
      exact hbad'.not_ge hr
    rcases hupper with ⟨hmono, hbound⟩ | hempty
    · have hm : (p.goal.cp : ℝ) ≤ 0 := by exact_mod_cast hmono
      have hmul := mul_le_mul_of_nonpos_left hle hm
      have hcorner := corners_sound hbox hs hbound
      rw [atMass_val] at hcorner
      dsimp [Form.val, packingPoint] at hmul hcorner ⊢
      linarith
    · have hcorner := corners_sound hbox hs hempty
      have hfloor : 0 ≤ ((5 * s - 1) / 11 - a) - (massEndpoint row).val (packingPoint a s 0) := by
        simpa [floor, packingPoint] using hcorner
      linarith

private theorem reduced_sound {c : Cell} {a s u : ℝ} {ws : List Proof}
    (hcheck : c.checkReduced ws = true) (hbox : c.Contains a s)
    (hu : (5 * s - 1) / 11 - a < u) :
    ∀ p ∈ c.reducedPrograms, (∀ g ∈ p.constraints, 0 ≤ g.val (packingPoint a s u)) →
      0 ≤ p.goal.val (packingPoint a s u) := by
  simp only [Cell.checkReduced, Bool.and_eq_true] at hcheck
  have hshape := hcheck.1
  simp only [Cell.shapeOK, decide_eq_true_eq] at hshape
  intro p hp hrows
  by_cases h : p.endpointsOK c = true
  · exact Program.endpoints_sound h hbox hshape.2.1 hu hrows
  · have hfail : p ∈ c.fallbackPrograms :=
      List.mem_filter.mpr ⟨hp, by simp [Bool.eq_false_of_not_eq_true h]⟩
    exact programs_sound hcheck.2 p hfail hrows

/-- The exact endpoint and fallback certificates bound the selected physical score. -/
theorem score_of_reduced_check {c : Cell} {a s u b d f : ℝ} {ws : List Proof}
    (hcheck : c.checkReduced ws = true) (hbox : c.Contains a s)
    (htrim : if c.zeroTrim then 3 * s - 1 - 3 * a ≤ 0 else 0 ≤ 3 * s - 1 - 3 * a)
    (ha : 0 ≤ a) (hWg : 0 ≤ s - 4 * a - ((5 * s - 1) / 11 - (24 * s - 7) / 33))
    (hgap : 0 ≤ (5 * s - 1) / 11 - (24 * s - 7) / 33)
    (hu : (5 * s - 1) / 11 - a < u)
    (hb : UpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) u
      (c.unitSurplus = true ∨ d = 0 ∧ f = a) (c.parity = false) b)
    (hd : UpperPackingDeficit s a u d)
    (hf : UpperPackingArm s a u ((24 * s - 7) / 33) ((5 * s - 1) / 11) f) :
    13 * u / 16 + 3 * (a + d) / 4 + 3 * f / 16 + packingTrimCost s a b ≤ (5 * s - 1) / 11 :=
  score_of_reduced_programs (reduced_sound hcheck hbox hu) hbox htrim ha hWg hgap hu hb hd hf

end Erdos361.Certificates.Row24UpperPacking
