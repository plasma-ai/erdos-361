module

public import Erdos361.MaskRepairGrid
public import Erdos361.ArithmeticRemoval
public import Erdos361.CycleArithmeticRemoval
import Mathlib.Tactic.Linarith

/-!
# Repairing a mask on the cyclic grid

Every possible subset sum in a mask supported on the selected open arcs
appears in the finite list of modular tests. A uniform arithmetic removal
budget for those tests therefore controls the excess of the mask size over
the extremal cardinality.
-/

@[expose] public section

namespace Erdos361

/-- The part of the mask whose representative lies inside one open grid arc. -/
noncomputable def gridMaskCell {n D : ℕ} (B : Finset (ZMod n)) (j : Fin D) : Finset (ZMod n) := by
  classical
  exact B.filter fun z => InGridCell n j z.val

/-- With a deletion budget for every listed test, one can extract an actual
avoiding subset of the representatives of the mask. -/
theorem repair_gridMask_of_deletions {a c : ℚ} {n D l r budget : ℕ} [NeZero n]
    (ha : 0 < a) (hc0 : 0 ≤ c) (hc1 : c < 1) (hfine : ⌊1 / a⌋₊ < D)
    (hl : (l : ℚ) = a * D) (hr : (r : ℚ) = c * D) (B : Finset (ZMod n))
    (hsupport : ∀ z ∈ B, InSelectedArc D n l r z.val) (hneg : ∀ z ∈ B, -z ∉ B)
    (hlocal : ∀ k, 3 ≤ k → k ≤ ⌊1 / a⌋₊ → ∀ j : Fin k → Fin D, ListedArcs j →
      ∃ E : Fin k → Finset (ZMod n), (∀ i, (E i).card ≤ budget) ∧
        ∀ x : Fin k → ZMod n, (∀ i, x i ∈ gridMaskCell B (j i) ∧ x i ∉ E i) →
          (∑ i, x i) ≠ 0) :
    ∃ S ⊆ B.image ZMod.val, Avoids S n ∧ S.card ≤ maximumSize c n ∧
      B.card ≤ S.card + (∑ p : gridPatterns D ⌊1 / a⌋₊, p.val.1) * budget := by
  classical
  let A := B.image ZMod.val
  have hn : 0 < n := NeZero.pos n
  have hD : 0 < D := Nat.zero_lt_of_lt hfine
  have hrep (x : ℕ) (hx : x ∈ A) : (x : ZMod n) ∈ B ∧ (x : ZMod n).val = x := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rw [ZMod.natCast_zmod_val]
    exact ⟨hz, rfl⟩
  have hselected (x : ℕ) (hx : x ∈ A) : InSelectedArc D n l r x :=
    (hrep x hx).2 ▸ hsupport _ (hrep x hx).1
  have hbounds (x : ℕ) (hx : x ∈ A) :=
    (inSelectedArc_iff hD hn hc0 hc1 hl hr).mp (hselected x hx)
  have hinterval (x : ℕ) (hx : x ∈ A) : ⌊a * n⌋₊ < x ∧ x < n :=
    ⟨(hbounds x hx).1, (hrep x hx).2 ▸ (x : ZMod n).val_lt⟩
  obtain ⟨color, hcolor⟩ := exists_mask_grid_color hD (A := A) (fun x hx => by
    obtain ⟨j, _, _, hj⟩ := hselected x hx
    exact ⟨j, hj⟩)
  have hcell (x : ℕ) (hx : x ∈ A) : (x : ZMod n) ∈ gridMaskCell B (color x) := by
    unfold gridMaskCell
    apply Finset.mem_filter.mpr
    exact ⟨(hrep x hx).1, (hrep x hx).2.symm ▸ hcolor x hx⟩
  obtain ⟨S, hSA, hav, hsize⟩ := exists_avoiding_of_pattern_deletions hn A hinterval
    (fun x hx y hy _ => sum_ne_of_mask_neg_disjoint hneg (hrep x hx).1 (hrep y hy).1)
    color (gridMaskCell B) hcell (gridPatterns D ⌊1 / a⌋₊)
    (fun hk hK x hx hsum => mem_gridPatterns_of_sum_eq hn hfine hk
      (hK.trans (div_floor_cutoff_le ha hn)) color x (fun i => hcolor _ (hx i)) hsum)
    budget (fun p => by
      obtain ⟨h3, hK, hj⟩ := (mem_gridPatterns p.val.2).mp p.property
      exact hlocal _ h3 hK _ hj)
  refine ⟨S, hSA, hav, ?_, ?_⟩
  · unfold maximumSize
    apply Finset.le_sup (f := Finset.card)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hav⟩
    intro x hx
    have h := hbounds x (hSA hx)
    exact Finset.mem_Icc.mpr ⟨by omega, h.2.1⟩
  · simpa only [A, Finset.card_image_of_injective _ (ZMod.val_injective n)] using hsize

/-- A prescribed local deletion budget repairs all masks below the same
threshold, provided its sum over all tested positions fits the error budget. -/
theorem gridMask_repair_of_budget {a c : ℚ} {D l r : ℕ}
    (ha : 0 < a) (hc0 : 0 ≤ c) (hc1 : c < 1) (hfine : ⌊1 / a⌋₊ < D)
    (hl : (l : ℚ) = a * D) (hr : (r : ℚ) = c * D) {ε η γ : ℝ}
    (hη : 0 < η) (hslots : ((∑ p : gridPatterns D ⌊1 / a⌋₊, p.val.1 : ℕ) : ℝ) * η ≤ ε)
    (hremove : ∀ k, 3 ≤ k → k ≤ ⌊1 / a⌋₊ → ∀ (n : ℕ) [NeZero n]
      (A : Fin k → Finset (ZMod n)),
      ((zeroSumTuples A).card : ℝ) < γ * (n : ℝ) ^ (k - 1) →
      ∃ E : Fin k → Finset (ZMod n), (∀ i, ((E i).card : ℝ) ≤ η * n) ∧
        ∀ x : Fin k → ZMod n, (∀ i, x i ∈ A i ∧ x i ∉ E i) → (∑ i, x i) ≠ 0) :
    ∀ (n : ℕ) [NeZero n] (B : Finset (ZMod n)),
      (∀ z ∈ B, InSelectedArc D n l r z.val) → (∀ z ∈ B, -z ∉ B) →
      (∀ k, 3 ≤ k → k ≤ ⌊1 / a⌋₊ → ∀ j : Fin k → Fin D, ListedArcs j →
        ((zeroSumTuples fun i => gridMaskCell B (j i)).card : ℝ) / (n : ℝ) ^ (k - 1) < γ) →
      ∃ S ⊆ B.image ZMod.val, Avoids S n ∧ S.card ≤ maximumSize c n ∧
        (B.card : ℝ) / n ≤ (S.card : ℝ) / n + ε := by
  classical
  let slots := ∑ p : gridPatterns D ⌊1 / a⌋₊, p.val.1
  intro n _ B hsupport hneg hfew
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let budget := ⌊η * n⌋₊
  obtain ⟨S, hsub, hav, hmax, hsize⟩ := repair_gridMask_of_deletions
      ha hc0 hc1 hfine hl hr B hsupport hneg (budget := budget) (by
    intro k hk hK j hj
    have hsmall := (div_lt_iff₀ (pow_pos hn (k - 1))).mp (hfew k hk hK j hj)
    obtain ⟨E, hcard, hclean⟩ := hremove k hk hK n _ hsmall
    exact ⟨E, fun i => Nat.le_floor (hcard i), hclean⟩)
  refine ⟨S, hsub, hav, hmax, ?_⟩
  have hsize' : (B.card : ℝ) ≤ S.card + (slots : ℝ) * budget := by exact_mod_cast hsize
  have hbound : (slots : ℝ) * budget ≤ ε * n := calc
    _ ≤ slots * (η * n) := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hη.le hn.le))
      (Nat.cast_nonneg slots)
    _ = ((slots : ℝ) * η) * n := (mul_assoc ..).symm
    _ ≤ ε * n := mul_le_mul_of_nonneg_right hslots hn.le
  apply (div_le_iff₀ hn).mpr
  rw [add_mul, div_mul_cancel₀ _ hn.ne']
  exact hsize'.trans (add_le_add_right hbound _)

/-- For a fixed bounded-arity grid, a single threshold works for all moduli.
Every mask below the threshold contains an avoiding set within `ε n` of
its cardinality. -/
theorem exists_gridMask_repair {a c : ℚ} {D l r : ℕ}
    (ha : 0 < a) (hc0 : 0 ≤ c) (hc1 : c < 1) (hfine : ⌊1 / a⌋₊ < D)
    (hl : (l : ℚ) = a * D) (hr : (r : ℚ) = c * D) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (n : ℕ) [NeZero n] (B : Finset (ZMod n)),
      (∀ z ∈ B, InSelectedArc D n l r z.val) → (∀ z ∈ B, -z ∉ B) →
      (∀ k, 3 ≤ k → k ≤ ⌊1 / a⌋₊ → ∀ j : Fin k → Fin D, ListedArcs j →
        ((zeroSumTuples fun i => gridMaskCell B (j i)).card : ℝ) / (n : ℝ) ^ (k - 1) < γ) →
      ∃ S ⊆ B.image ZMod.val, Avoids S n ∧ S.card ≤ maximumSize c n ∧
        (B.card : ℝ) / n ≤ (S.card : ℝ) / n + ε := by
  classical
  let slots := ∑ p : gridPatterns D ⌊1 / a⌋₊, p.val.1
  let η := ε / ((slots : ℝ) + 1)
  have hden : 0 < (slots : ℝ) + 1 := by positivity
  have hη : 0 < η := div_pos hε hden
  obtain ⟨γ, hγ, hremove⟩ := uniform_arithmetic_removal ⌊1 / a⌋₊ hη
  have hslots : (slots : ℝ) * η ≤ ε := by
    calc
      (slots : ℝ) * η ≤ ((slots : ℝ) + 1) * η := by nlinarith only [hη.le]
      _ = ε := by dsimp [η]; field_simp
  exact ⟨γ, hγ, gridMask_repair_of_budget ha hc0 hc1 hfine hl hr hη hslots hremove⟩

end Erdos361
