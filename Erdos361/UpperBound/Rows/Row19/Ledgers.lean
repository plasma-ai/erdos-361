module

public import Erdos361.Certificates.T4Generator.Ledger
public import Erdos361.UpperBound.Rows.Row19.Cutoffs
public import Erdos361.UpperBound.Rows.Row19.Generator

import Erdos361.UpperBound.Rows.Row19.Refined
import Erdos361.UpperBound.Rows.Row19.Sixfold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rectangles of the row 19 ledgers

Every cell of a generator run at cutoff `z` with benchmark `B ≤ r(z)` bounds the profile by the
ramp on the collar `[z - 11σ/3, z + 11σ/8]` with `σ = r(z) - B`. With the sixfold
rectangle and the refined short rectangles, a checked ledger covers its target. -/

@[expose] public section

namespace Erdos361.Row19

open Erdos361.Certificates Erdos361.Certificates.T4Generator

/-- The ramp bounds the profile throughout a rectangle. -/
def RectValid (R : Rect) : Prop :=
  ∀ s : ℝ, (R.sLo.val : ℝ) ≤ s → s ≤ R.sHi.val →
    ScaledPrefixBound 420 s (ramp s) R.aLo.val R.aHi.val

/-- The real value of the ramp inverse. -/
theorem cast_rampInv (B : NQ) : ((rampInv B).val : ℝ) = 11 / 3 * B.val + 1 / 10 := by
  norm_num [rampInv, NQ.val_add, NQ.val_mul, NQ.val_ofFrac]

/-- The real value of the collar end, when the bound is at most the ramp at the cutoff. -/
theorem cast_collarEnd {z B : NQ} (h : NQ.le (rampInv B) z = true) :
    ((collarEnd z B).val : ℝ) = (11 * z.val - 11 * B.val - 3 / 10) / 8 := by
  have hz := cast_le h
  rw [cast_rampInv] at hz
  have hB : (0 : ℝ) ≤ B.val := by exact_mod_cast NQ.val_nonneg B
  norm_num [collarEnd, NQ.val_divNat, NQ.val_tsub, NQ.val_add, NQ.val_nsmul, NQ.val_ofFrac]
  rw [max_eq_left (by linarith)]
  ring

/-- A checked cell of a run whose rows hold gives the ramp on the
collar rectangle of the cell. -/
theorem cellRect_valid {r : Run} (hr : runOK r = true) (hrows : RunRows r)
    (hb : belowRamp r = true) {c : Cell} (hc : c ∈ r.cells) : RectValid (cellRect r c) := by
  intro s hs₀ hs₁
  have hz := cast_le hb
  rw [cast_rampInv] at hz
  simp only [cellRect, cast_rampInv, cast_collarEnd hb] at hs₀ hs₁
  have h := scaled_of_cell hr hrows hc
  have hB : (r.benchmark.val : ℝ) = ramp r.cutoff.val - (ramp r.cutoff.val - r.benchmark.val) := by
    ring
  rw [hB] at h
  refine collar h ?_ ?_ <;> unfold ramp <;> linarith

/-- The ramp holds on the sixfold rectangle. -/
theorem sixfoldRect_valid : RectValid sixfoldRect := by
  intro s hs₀ hs₁
  norm_num [sixfoldRect, NQ.val_ofFrac] at hs₀ hs₁ ⊢
  refine (scaled_sixfold hs₀ hs₁).mono ?_ le_rfl le_rfl
  unfold ramp
  linarith

/-- The ramp holds on every refined short rectangle. -/
theorem refinedRect_valid {R : Rect} (h : refinedOK R = true) : RectValid R := by
  simp only [refinedOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  have e₁ := cast_le h₁
  have e₂ := cast_le h₂
  have e₃ := cast_le h₃
  have e₄ := cast_le h₄
  norm_num [NQ.val_ofFrac, NQ.val_divNat, NQ.val_add, NQ.val_nsmul] at e₁ e₂ e₃ e₄
  intro s hs₀ hs₁
  refine (scaled_refined (by linarith) (by linarith)).mono le_rfl ?_ ?_
  · simpa [ledgerStart] using e₃
  · linarith

/-- **The ledgers.** A checked ledger whose rectangles are valid gives the ramp on its target. -/
theorem ledger_sound {rects : List Rect} {target : Rect} {slabs : List Slab}
    (h : ledgerOK rects target slabs = true) (hv : ∀ R ∈ rects, RectValid R) {s : ℝ}
    (hs₀ : (target.sLo.val : ℝ) ≤ s) (hs₁ : s ≤ target.sHi.val) :
    ScaledPrefixBound 420 s (ramp s) target.aLo.val target.aHi.val := by
  apply ScaledPrefixBound.of_cover
  intro a ha₀ ha₁
  obtain ⟨R, hR, hsl, hsr, hal, har⟩ := ledgerOK_sound h hs₀ hs₁ ha₀ ha₁
  exact ⟨_, _, hal, har, hv R hR s hsl hsr⟩

end Erdos361.Row19
