module

public import Erdos361.CircleGridReflection
public import Erdos361.GridCharacterApproximation
public import Erdos361.MaskApproximationBoxes
public import Mathlib.Analysis.Fourier.ZMod

@[expose] public section

namespace Erdos361

/-- All first-coordinate open cells whose indices lie between the two cut marks. -/
def selectedGridLabels (D l r : ℕ) : Finset (Fin D × Bool) :=
  Finset.univ.filter fun p => p.2 = false ∧ l ≤ p.1.val ∧ p.1.val < r

/-- The first coordinate is fixed. Each other coordinate is a character frequency. -/
noncomputable def gridBoxLabel {n d : ℕ} [NeZero n] (D H : ℕ) [NeZero D] [NeZero H]
    (ξ : Fin d → ZMod n) (x : ZMod n) : (Fin D × Bool) × (Fin d → Fin H × Bool) :=
  (circleGridLabel D (ZMod.toAddCircle x),
    fun i => circleGridLabel H (ZMod.toAddCircle (ξ i * x)))

/-- The residues whose phase labels lie in the mask. -/
noncomputable def gridMaskPoints {n D H d : ℕ} [NeZero n] [NeZero D] [NeZero H]
    (ξ : Fin d → ZMod n) (M : Finset ((Fin D × Bool) × (Fin d → Fin H × Bool))) :
    Finset (ZMod n) := Finset.univ.filter fun x => gridBoxLabel D H ξ x ∈ M

/-- An admissible box mask uses only the allowed first-coordinate labels and
never contains both a box and its reflected box. -/
def AdmissibleGridMask {D H d : ℕ} [NeZero D] [NeZero H] (l r : ℕ)
    (M : Finset ((Fin D × Bool) × (Fin d → Fin H × Bool))) : Prop :=
  (∀ p ∈ M, p.1 ∈ selectedGridLabels D l r) ∧
    ∀ p ∈ M, boxReflection (circleGridReflection D) (circleGridReflection H) d p ∉ M

theorem gridBoxLabel_neg {n D H d : ℕ} [NeZero n] [NeZero D] [NeZero H]
    (ξ : Fin d → ZMod n) (x : ZMod n) :
    gridBoxLabel D H ξ (-x) =
      boxReflection (circleGridReflection D) (circleGridReflection H) d (gridBoxLabel D H ξ x) := by
  apply Prod.ext
  · change circleGridLabel D (ZMod.toAddCircle (-x)) = _
    rw [map_neg, circleGridLabel_neg]
    rfl
  · funext i
    change circleGridLabel H (ZMod.toAddCircle (ξ i * -x)) = _
    rw [mul_neg, map_neg, circleGridLabel_neg]
    rfl

theorem gridMaskPoints_neg_free {n D H d l r : ℕ} [NeZero n] [NeZero D] [NeZero H]
    {M : Finset ((Fin D × Bool) × (Fin d → Fin H × Bool))} (hM : AdmissibleGridMask l r M)
    (ξ : Fin d → ZMod n) {x : ZMod n} (hx : x ∈ gridMaskPoints ξ M) :
    -x ∉ gridMaskPoints ξ M := by
  intro hnx
  have hmem := (Finset.mem_filter.mp hnx).2
  rw [gridBoxLabel_neg (D := D) (H := H)] at hmem
  exact hM.2 _ (Finset.mem_filter.mp hx).2 hmem

theorem mem_selectedGridLabels_iff {D n l r : ℕ} [NeZero D] [NeZero n] (x : ZMod n) :
    circleGridLabel D (ZMod.toAddCircle x) ∈ selectedGridLabels D l r ↔
      InSelectedArc D n l r x.val := by
  let p := circleGridLabel D (ZMod.toAddCircle x)
  constructor
  · intro h
    obtain ⟨hb, hl, hr⟩ := (Finset.mem_filter.mp h).2
    exact ⟨p.1, hl, hr, (circleGridLabel_zmod_open_iff x p.1).mp (Prod.ext rfl hb)⟩
  · rintro ⟨j, hl, hr, hcell⟩
    rw [(circleGridLabel_zmod_open_iff x j).mpr hcell]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hl, hr⟩

theorem gridMaskPoints_selected {n D H d l r : ℕ} [NeZero n] [NeZero D] [NeZero H]
    {M : Finset ((Fin D × Bool) × (Fin d → Fin H × Bool))} (hM : AdmissibleGridMask l r M)
    (ξ : Fin d → ZMod n) {x : ZMod n} (hx : x ∈ gridMaskPoints ξ M) :
    InSelectedArc D n l r x.val :=
  (mem_selectedGridLabels_iff x).mp (hM.1 _ (Finset.mem_filter.mp hx).2)

end Erdos361
