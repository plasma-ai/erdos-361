module

public import Erdos361.MaskApproximation
import Erdos361.UniformGridParameters
import Mathlib.Tactic.Linarith

public section

namespace Erdos361

/-- For one fixed pair of grids and one fixed phase dimension, every large
modulus has a near-maximizing sparse mask. Every admissible mask below the
larger removal threshold satisfies the converse density bound. -/
theorem exists_uniform_grid_masks {c : ℚ} (hc0 : 0 < c) (hc1 : c < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (D H : ℕ) (_ : NeZero D) (_ : NeZero H) (d K l r : ℕ) (γ : ℝ), 0 < γ ∧
    ∃ N : ℕ, 0 < N ∧
      (∀ (n : ℕ) [NeZero n], N ≤ n →
        ∃ (ξ : Fin d → ZMod n) (M : Finset ((Fin D × Bool) × (Fin d → Fin H × Bool))),
          AdmissibleGridMask l r M ∧
          (maximumSize c n : ℝ) / n ≤ (gridMaskPoints ξ M).card / (n : ℝ) + δ ∧
          ∀ k, 3 ≤ k → k ≤ K → ∀ j : Fin k → Fin D, ListedArcs j →
            ((zeroSumTuples fun i => gridMaskCell (gridMaskPoints ξ M) (j i)).card : ℝ) /
              (n : ℝ) ^ (k - 1) ≤ γ / 4) ∧
      ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ (ξ : Fin d → ZMod n)
        (M : Finset ((Fin D × Bool) × (Fin d → Fin H × Bool))), AdmissibleGridMask l r M →
        (∀ k, 3 ≤ k → k ≤ K → ∀ j : Fin k → Fin D, ListedArcs j →
          ((zeroSumTuples fun i => gridMaskCell (gridMaskPoints ξ M) (j i)).card : ℝ) /
            (n : ℝ) ^ (k - 1) < γ) →
        (gridMaskPoints ξ M).card / (n : ℝ) ≤ (maximumSize c n : ℝ) / n + δ := by
  obtain ⟨a, θ, D, l, r, ha, hac, hθ, hθ1, hmargin, heven, hfine, hl, hr⟩ :=
    exists_uniform_grid_parameters hc0 hδ
  let _ : NeZero D := ⟨(Nat.zero_lt_of_lt hfine).ne'⟩
  obtain ⟨γ, hγ, hrepair⟩ := exists_gridMask_repair ha hc0.le hc1 hfine hl hr hδ
  obtain ⟨H, hH, d, N, hN, hcover⟩ :=
    exists_sparse_grid_masks ha hac hc1 heven hfine hl hr hθ hθ1 hγ hmargin
  let _ := hH
  refine ⟨D, H, inferInstance, hH, d, ⌊1 / a⌋₊, l, r, γ, hγ, N, hN, ?_, ?_⟩
  · intro n _ hn
    obtain ⟨ξ, M, hM, hsize, hcounts⟩ := hcover n hn
    refine ⟨ξ, M, hM, hsize, fun k hk hK j hj => (hcounts k hk hK j hj).trans ?_⟩
    linarith only [hγ]
  · intro n _ _ ξ M hM hcounts
    obtain ⟨S, _, _, hmax, hsize⟩ := hrepair n (gridMaskPoints ξ M)
      (fun _ => gridMaskPoints_selected hM ξ) (fun _ => gridMaskPoints_neg_free hM ξ) hcounts
    exact hsize.trans (add_le_add_left (div_le_div_of_nonneg_right (by exact_mod_cast hmax)
      (Nat.cast_nonneg n)) _)

end Erdos361
