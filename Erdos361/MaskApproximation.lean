module

public import Erdos361.MaskApproximationCounts
public import Erdos361.MaskApproximationDomain
public import Erdos361.MaskApproximationRepair
public import Erdos361.MaskDensityBudget
public import Erdos361.ReflectedCellMass

@[expose] public section

namespace Erdos361

open scoped ComplexConjugate

/-- The sparse mask argument with prescribed grid size and a prescribed
lower cutoff for the modulus. -/
theorem sparse_grid_masks_of_bounds {a c : ℚ} {D l r H d N : ℕ} [NeZero D] [NeZero H]
    (ha : 0 < a) (hac : a < c) (hc : c < 1) (heven : 2 ∣ D) (hfine : ⌊1 / a⌋₊ < D)
    (hl : (l : ℚ) = a * D) (hr : (r : ℚ) = c * D)
    {θ γ δ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hdim : ⌈4 / (maskFourierTolerance ⌊1 / a⌋₊ θ γ) ^ 2⌉₊ = d)
    (hgrid : ∀ (n : ℕ) [NeZero n] (r x : ZMod n),
      ‖ZMod.stdAddChar (-(x * r)) -
          conj (circleGridCenter H (circleGridLabel H (ZMod.toAddCircle (r * x))))‖ ≤
        maskFourierTolerance ⌊1 / a⌋₊ θ γ / 4)
    (hNf : ∀ n ≥ N, ∀ k ≤ ⌊1 / a⌋₊,
      θ⁻¹ ^ k * ((k.choose 2 : ℝ) / n + k * maskFourierTolerance ⌊1 / a⌋₊ θ γ) ≤ γ / 8)
    (hNd : ∀ n ≥ N, ∀ A B : ℕ,
      maximumSize c n ≤ A + ⌊a * n⌋₊ + D →
      (A : ℝ) ≤ B + θ * n → (maximumSize c n : ℝ) / n ≤ B / n + δ) :
    ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∃ (ξ : Fin d → ZMod n) (M : Finset ((Fin D × Bool) × (Fin d → Fin H × Bool))),
        AdmissibleGridMask l r M ∧
        (maximumSize c n : ℝ) / n ≤ (gridMaskPoints ξ M).card / (n : ℝ) + δ ∧
        ∀ k, 3 ≤ k → k ≤ ⌊1 / a⌋₊ → ∀ j : Fin k → Fin D, ListedArcs j →
          ((zeroSumTuples fun i => gridMaskCell (gridMaskPoints ξ M) (j i)).card : ℝ) /
            (n : ℝ) ^ (k - 1) ≤ γ / 8 := by
  classical
  subst d
  let η := maskFourierTolerance ⌊1 / a⌋₊ θ γ
  have hη : 0 < η := maskFourierTolerance_pos _ hθ hγ
  intro n _ hn
  obtain ⟨A, hsub, havoid, hedge, hneg, hsize⟩ :=
    exists_grid_trimmed_residues a hc (NeZero.pos D) heven (NeZero.pos n)
  have hcap (x) (hx : x ∈ A) : x < n := by
    apply (Finset.mem_Icc.mp (hsub hx)).2.trans_lt
    apply (Nat.floor_lt' (NeZero.ne n)).mpr
    simpa using mul_lt_mul_of_pos_right hc (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℚ) < n)
  let π (x : ZMod n) := circleGridLabel D (ZMod.toAddCircle x)
  let bins (r x : ZMod n) := circleGridLabel H (ZMod.toAddCircle (r * x))
  let center (b : Fin H × Bool) := conj (circleGridCenter H b)
  have heligible (z : ZMod n) (hz : z ∈ A.image (fun x : ℕ => (x : ZMod n))) :
      π z ∈ selectedGridLabels D l r := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    apply (mem_selectedGridLabels_iff _).mpr
    rw [ZMod.val_natCast_of_lt (hcap x hx)]
    obtain ⟨hlow, hupp⟩ := Finset.mem_Icc.mp (hsub hx)
    exact (inSelectedArc_iff (NeZero.pos D) (NeZero.pos n) (ha.trans hac).le hc hl hr).mpr
      ⟨hlow, hupp, hedge x hx⟩
  have hfree (p : Fin D × Bool) (hp : p ∈ selectedGridLabels D l r) :
      circleGridReflection D p ≠ p := by
    obtain ⟨j, b⟩ := p
    have hb : b = false := (Finset.mem_filter.mp hp).2.1
    subst b
    exact circleGridReflection_open_ne_self heven j
  obtain ⟨ξ, M, hel, hsep, _, hmass, hdom, hfourier⟩ := exists_regular_reflected_mask π bins
    center (by simp [center]) hη hθ (hgrid n) (by simp [bins])
    (circleGridReflection D) (circleGridReflection H)
    (circleGridReflection_involutive _) (circleGridReflection_involutive _)
    (by simp [π, circleGridLabel_neg]) (by simp [bins, circleGridLabel_neg])
    (selectedGridLabels D l r) hfree _ heligible hneg
  let B := gridMaskPoints ξ M
  refine ⟨ξ, M, ⟨hel, hsep⟩, ?_, ?_⟩
  · apply hNd n hn _ B.card hsize
    apply hmass.trans (add_le_add ?_ le_rfl)
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro k hk hK j hj
    have hcount := fitted_mask_listed_count_le π (fun j => (j, false))
      (fun j x => circleGridLabel_zmod_open_iff x j) havoid hcap (gridBoxLabel D H ξ) B
      (η := η) hθ ⟨hdom, hfourier⟩ hk (hK.trans_lt hfine) hj
    rw [zeroSumCount_indicator (by omega)] at hcount
    refine le_trans ?_ (hcount.trans (hNf n hn k hK))
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro x hx
    simp only [zeroSumTuples, gridMaskCell, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simpa only [maskArcSlice, Finset.mem_filter, Finset.mem_univ, true_and, B] using hx

/-- A single finite grid admits a large sparse mask for every sufficiently large modulus. -/
theorem exists_sparse_grid_masks {a c : ℚ} {D l r : ℕ} [NeZero D]
    (ha : 0 < a) (hac : a < c) (hc : c < 1) (heven : 2 ∣ D) (hfine : ⌊1 / a⌋₊ < D)
    (hl : (l : ℚ) = a * D) (hr : (r : ℚ) = c * D)
    {θ γ δ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hγ : 0 < γ) (hmargin : (a : ℝ) + θ < δ) :
    ∃ H : ℕ, ∃ _ : NeZero H, ∃ d N : ℕ, 0 < N ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∃ (ξ : Fin d → ZMod n) (M : Finset ((Fin D × Bool) × (Fin d → Fin H × Bool))),
        AdmissibleGridMask l r M ∧
        (maximumSize c n : ℝ) / n ≤ (gridMaskPoints ξ M).card / (n : ℝ) + δ ∧
        ∀ k, 3 ≤ k → k ≤ ⌊1 / a⌋₊ → ∀ j : Fin k → Fin D, ListedArcs j →
          ((zeroSumTuples fun i => gridMaskCell (gridMaskPoints ξ M) (j i)).card : ℝ) /
            (n : ℝ) ^ (k - 1) ≤ γ / 8 := by
  classical
  let K := ⌊1 / a⌋₊
  let η := maskFourierTolerance K θ γ
  have hη : 0 < η := maskFourierTolerance_pos K hθ hγ
  obtain ⟨H, hH, hgrid⟩ := exists_grid_character_approximation hη
  let _ := hH
  obtain ⟨Nf, hNfpos, hNf⟩ := exists_mask_count_cutoff K hθ hθ1 hγ
  obtain ⟨Nd, hNdpos, hNd⟩ := exists_cutoff_for_rounded_density c a D θ 0 δ ha.le
    (by simpa only [add_zero] using hmargin)
  refine ⟨H, hH, ⌈4 / η ^ 2⌉₊, max Nf Nd, hNfpos.trans_le (le_max_left _ _), ?_⟩
  apply sparse_grid_masks_of_bounds ha hac hc heven hfine hl hr hθ hγ rfl hgrid
  · exact fun n hn => hNf n ((le_max_left _ _).trans hn)
  · intro n hn A B htrim hmass
    exact hNd n ((le_max_right _ _).trans hn) A B htrim (by simpa only [zero_mul, add_zero])

end Erdos361
