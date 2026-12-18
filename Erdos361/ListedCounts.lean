module

public import Erdos361.ArcReduction
public import Erdos361.FourierMaskBound
public import Erdos361.RepeatedTuples

/-!
# The normalized zero-sum count for a listed tuple of arcs

Restriction to the selected cells converts each contributing modular tuple into
an ordinary sum of `n`. On an avoiding set, the repeated-coordinate bound then
controls the exact statistic used in the Fourier estimates.
-/

@[expose] public section

namespace Erdos361

/-- Elements of an avoiding-set candidate in one open grid cell, viewed as residues. -/
noncomputable def arcSlice {D : ℕ} (n : ℕ) [NeZero n] (A : Finset ℕ) (j : Fin D) :
    Finset (ZMod n) := by
  classical
  exact Finset.univ.filter (fun y => y.val ∈ A ∧ InGridCell n j y.val)

@[simp] theorem mem_arcSlice {D n : ℕ} [NeZero n] {A : Finset ℕ} {j : Fin D} {y : ZMod n} :
    y ∈ arcSlice n A j ↔ y.val ∈ A ∧ InGridCell n j y.val := by
  classical
  simp [arcSlice]

/-- The Fourier statistic for a listed tuple of `k` cells in an avoiding set
is at most `k.choose 2 / n`. The cells may occur more than once. -/
theorem listed_zeroSumCount_le {D n k : ℕ} [NeZero n] {A : Finset ℕ} (hA : Avoids A n)
    (hk : 3 ≤ k) (hfine : k < D) {j : Fin k → Fin D} (hlisted : ListedArcs j) :
    zeroSumCountReal (fun i x => if x ∈ arcSlice n A (j i) then 1 else 0) ≤
      (k.choose 2 : ℝ) / n := by
  classical
  rw [zeroSumCount_indicator (by omega)]
  apply normalized_tuple_count_of_avoids_le hk hA
  · intro x hx i
    exact (mem_arcSlice.mp ((Finset.mem_filter.mp hx).2.2 i)).1
  · intro x hx
    obtain ⟨hsum, hcells⟩ := (Finset.mem_filter.mp hx).2
    apply (sum_eq_iff_listed_modular_zero (Nat.pos_of_ne_zero (NeZero.ne n)) hfine
      (fun i => (mem_arcSlice.mp (hcells i)).2)).mpr
    exact ⟨hlisted, by simpa using hsum⟩

/-- Restrict a mask of residues to one grid cell. -/
noncomputable def maskArcSlice {D n : ℕ} (B : Finset (ZMod n)) (j : Fin D) : Finset (ZMod n) := by
  classical
  exact B.filter (fun x => InGridCell n j x.val)

@[simp] theorem mem_maskArcSlice {D n : ℕ} {B : Finset (ZMod n)} {j : Fin D} {y : ZMod n} :
    y ∈ maskArcSlice B j ↔ y ∈ B ∧ InGridCell n j y.val := by
  classical
  simp [maskArcSlice]

/-- The listed count of a mask large on the cells of a Fourier approximation is
bounded by the avoiding-set count plus the errors of its `k` factors, scaled by `θ⁻ᵏ`. -/
theorem listed_mask_zeroSumCount_le {D n k : ℕ} [NeZero n] {A : Finset ℕ} (hA : Avoids A n)
    (hk : 3 ≤ k) (hfine : k < D) {j : Fin k → Fin D} (hlisted : ListedArcs j)
    (B : Finset (ZMod n)) (g : Fin k → ZMod n → ℝ) {θ η : ℝ} (hθ : 0 < θ)
    (hg : ∀ i x, 0 ≤ g i x ∧ g i x ≤ 1)
    (hdom : ∀ i x, x ∈ B → InGridCell n (j i) x.val → θ ≤ g i x)
    (herr : ∀ i r, ‖fourierCoeff (fun x => (((if x ∈ arcSlice n A (j i) then 1 else 0) -
      g i x : ℝ) : ℂ)) r‖ ≤ η) :
    zeroSumCountReal (fun i x => if x ∈ maskArcSlice B (j i) then 1 else 0) ≤
      θ⁻¹ ^ k * ((k.choose 2 : ℝ) / n + (k : ℝ) * η) := by
  classical
  let f (i : Fin k) (x : ZMod n) : ℝ := if x ∈ arcSlice n A (j i) then 1 else 0
  let b (i : Fin k) (x : ZMod n) : ℝ := if x ∈ maskArcSlice B (j i) then 1 else 0
  have hf (i x) : 0 ≤ f i x ∧ f i x ≤ 1 := by unfold f; split <;> norm_num
  have hb (i x) : 0 ≤ b i x := by unfold b; split <;> norm_num
  have hbg (i x) : θ * b i x ≤ g i x := by
    unfold b
    split_ifs with h
    · simpa using hdom i x (mem_maskArcSlice.mp h).1 (mem_maskArcSlice.mp h).2
    · simpa using (hg i x).1
  have h := zeroSumCount_mask_bound (ι := Fin k) (by simpa using hk) f g b hf hg hb hθ hbg herr
  simp only [Fintype.card_fin] at h
  have ha : zeroSumCountReal f ≤ (k.choose 2 : ℝ) / n := listed_zeroSumCount_le hA hk hfine hlisted
  rw [inv_pow, mul_comm, ← div_eq_mul_inv]
  exact h.trans (div_le_div_of_nonneg_right (add_le_add_left ha _) (pow_nonneg hθ.le _))

end Erdos361
