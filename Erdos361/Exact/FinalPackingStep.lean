module

public import Erdos361.Exact.FinalPackingArms
public import Erdos361.Certificates.Row24UpperPacking.Cells
public import Erdos361.Certificates.Row24UpperPacking.CornerCapsSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The strict score comparison for a step-two donor -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24UpperPacking

variable {a s p d f : ℝ}

set_option maxHeartbeats 2000000 in
/-- The lower edges of the cells admitting this branch satisfy one of three affine bounds. -/
private theorem step_corners :
    cells.all (fun c => c.parity || (decide (c.s₀ < c.s₁) &&
      (c.cornersOK ⟨66, -75, 0, 0, 26⟩ ||
        (decide (13253 / 30240 ≤ c.s₀) && c.cornersOK ⟨11, -14, 0, 0, 5⟩) ||
        c.cornersOK ⟨105, -75, 0, 0, 22 - 1 / 100000⟩))) = true := by
  decide +kernel

private theorem step_regions {c : Cell} (hc : c ∈ cells) (hbox : c.Contains a s)
    (hpar : c.parity = false) :
    75 * s - 26 ≤ 66 * a ∨ (13253 / 30240 ≤ s ∧ 14 * s - 5 ≤ 11 * a) ∨
      75 * s - 22 < 105 * a := by
  have h := List.all_eq_true.mp step_corners c hc
  simp only [hpar, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hwidth, (h₁ | ⟨ht, h₂⟩) | h₃⟩ := h
  · have hr := corners_sound hbox hwidth h₁
    norm_num [Certificates.Row24Signed.Form.val, packingPoint] at hr
    exact Or.inl (by linarith)
  · have hr := corners_sound hbox hwidth h₂
    have hl := hbox (Certificates.Row24Signed.cutoff.sub (.const c.s₀))
      (by simp [Cell.trapezoidRows])
    have ht' := (Rat.cast_le (K := ℝ)).mpr ht
    norm_num [Certificates.Row24Signed.Form.val, packingPoint] at hr
    norm_num [packingPoint] at hl ht'
    exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · have hr := corners_sound hbox hwidth h₃
    norm_num [Certificates.Row24Signed.Form.val, packingPoint] at hr
    exact Or.inr (Or.inr (by linarith))

private theorem step_trim (s a b : ℝ) :
    packingTrimCost s a b ≤ 0 ∨ packingTrimCost s a b ≤ (3 * s - 1 - 3 * a) / 2 ∨
      (packingTrimCost s a b ≤ 3 * (3 * s - 1 - 3 * a) / 4 ∧
       packingTrimCost s a b ≤ 3 * (3 * s - 1 - 3 * a) / 4 - (b - (1 - 2 * s)) / 2) := by
  have h := packingTrimCost_le s a b
  rcases le_total (3 * s - 1 - 3 * a) 0 with hε | hε
  · rw [packingTrim, max_eq_left hε] at h
    exact Or.inl (by linarith)
  rw [packingTrim, max_eq_right hε] at h
  refine Or.inr ?_
  dsimp only [packingTrimCost, packingTrim]
  rw [max_eq_right hε]
  split
  · rcases max_choice ((3 * s - 1 - 3 * a) / 2)
        (3 * (3 * s - 1 - 3 * a) / 4 - (b - (1 - 2 * s)) / 2) with h | h
    · exact Or.inl h.le
    · exact Or.inr ⟨by linarith, h.le⟩
  · exact Or.inr ⟨le_rfl, by linarith⟩

set_option maxHeartbeats 5000000 in
/-- On the cells where the step-two donor is allowed, its score misses the ramp. -/
theorem final_packing_step {c : Cell} (hc : c ∈ cells) (hbox : c.Contains a s)
    (hpar : c.parity = false) (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9)
    (haβ : a ≤ (24 * s - 7) / 33) (haMax : a ≤ 27 / 250)
    (hp : (5 * s - 1) / 11 - a ≤ p) (hd : FinalDeficit s a p d) (hf : FinalArm s a p f)
    (hu : p ≤ (s - 4 * a - ((5 * s - 1) / 11 - (24 * s - 7) / 33)) / 2)
    (h8 : p ≤ (1 - 8 * a - 6 * ((5 * s - 1) / 11 - (24 * s - 7) / 33)) / 16)
    (h10 : p ≤ (22 * a - 2) / 16)
    (hscore : (5 * s - 1) / 11 ≤ 13 * p / 16 + 3 * (a + d) / 4 + 3 * f / 16 +
      packingTrimCost s a (a + 2 * p + ((5 * s - 1) / 11 - (24 * s - 7) / 33))) : False := by
  have hr := step_regions hc hbox hpar
  have ht := step_trim s a (a + 2 * p + ((5 * s - 1) / 11 - (24 * s - 7) / 33))
  generalize packingTrimCost s a _ = t at ht hscore
  dsimp only [FinalArm] at hf
  rcases hd with rfl | rfl | rfl <;>
    rcases hf with rfl | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ <;>
    rcases ht with ht | ht | ⟨ht, ht'⟩ <;>
    rcases hr with hr | ⟨hr, hr'⟩ | hr <;> linarith


end Erdos361.Reciprocal
