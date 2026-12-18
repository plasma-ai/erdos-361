module

public import Erdos361.MaskStatisticsRelations

/-!
# Bounds for the grid statistics

The scale controls the small orbit orders and the mass near grid endpoints.
The degree bounds the frequencies of the smoothing kernel. The rows needed
for correlations are differences of two polynomial frequencies.
-/

@[expose] public section

namespace Erdos361

/-- Common scale for grid sizes `D` and `H`, `d` auxiliary phases, tuple
arity at most `K`, and score tolerance `1 / p`. -/
def gridScoreScale (D H d K p : ℕ) : ℕ :=
  2 * (3 * max D H + 1) * ((2 * D) * (2 * H) ^ d * (d + 1) + 1) * (K + 1) * p

/-- Degree bound for the finite smoothing kernel at the given scale. -/
def gridSmoothingDegree (S : ℕ) : ℕ := 16 * (S + 1) ^ 5

/-- Bound on each entry of an affine row used to score the grid masks. -/
def gridScoreRowBound (D H d K p : ℕ) : ℕ :=
  2 * gridSmoothingDegree (gridScoreScale D H d K p)

/-- There are at most `(2L+1)^(d+1)` affine rows with every entry bounded by `L`. -/
theorem card_affine_rows_le {d L : ℕ} (rows : Finset (AffineFreq d))
    (hrows : ∀ a ∈ rows, (∀ j, (a.1 j).natAbs ≤ L) ∧ a.2.natAbs ≤ L) :
    rows.card ≤ (2 * L + 1) ^ (d + 1) := by
  classical
  let M := 2 * L + 1
  let unpack (k : (Fin d → Fin M) × Fin M) : AffineFreq d :=
    (fun i => (k.1 i).val - (L : ℤ), (k.2.val : ℤ) - L)
  let encode (z : ℤ) (hz : z.natAbs ≤ L) : Fin M := ⟨(z + (L : ℤ)).toNat, by dsimp [M]; omega⟩
  have hunpack (z : ℤ) (hz : z.natAbs ≤ L) : ((encode z hz).val : ℤ) - (L : ℤ) = z := by
    dsimp [encode]
    omega
  have hsub : rows ⊆ Finset.univ.image unpack := by
    intro a ha
    obtain ⟨hfree, hconst⟩ := hrows a ha
    refine Finset.mem_image.mpr ⟨(fun i => encode (a.1 i) (hfree i), encode a.2 hconst),
      Finset.mem_univ _, Prod.ext (funext fun i => hunpack _ (hfree i)) (hunpack _ hconst)⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [M, pow_succ]

end Erdos361
