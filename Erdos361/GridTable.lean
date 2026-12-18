module

public import Erdos361.MaskStatisticsGrid
public import Erdos361.MaskApproximationRepair
public import Erdos361.FourierMaskBound
public import Erdos361.PhaseTable
public import Erdos361.ScoredMasks

/-!
# A gcd table from the fixed family of grid masks

For one choice of the two grids and the phase dimension, there are finitely
many admissible masks. The density and the listed counts have rational scores
determined by finitely many affine frequency tests.
-/

@[expose] public section

namespace Erdos361

/-- Normalized number of zero-sum tuples taken from a specified list of cells. -/
noncomputable def gridTupleDensity {D n k : ℕ} [NeZero n]
    (B : Finset (ZMod n)) (j : Fin k → Fin D) : ℝ :=
  ((zeroSumTuples fun i => gridMaskCell B (j i)).card : ℝ) / (n : ℝ) ^ (k - 1)

/-- Approximate statistics give a common finite list of candidate scores. -/
theorem exists_grid_scored_mask_candidates {D H d K l r N : ℕ} [NeZero D] [NeZero H]
    (c ε : ℚ) {δ γ ρ : ℝ} (hbudget : δ + ρ ≤ (ε : ℝ))
    (hγ : 0 < γ) (hργ : ρ ≤ γ / 8) (hN : 0 < N)
    (tests : Finset (AffineFreq d)) (mean : GridBoxMask D H d → Finset (AffineFreq d) → ℚ)
    (corr : GridBoxMask D H d → ↥(gridPatterns D K) → Finset (AffineFreq d) → ℚ)
    (hscores : ∀ (n : ℕ) [NeZero n] (ξ : Fin d → ZMod n) (M : GridBoxMask D H d),
      let p := AffineFreq.pattern tests ξ
      (|((gridMaskPoints ξ M).card : ℝ) / n - (mean M p : ℝ)| ≤ ρ) ∧
      ∀ t : ↥(gridPatterns D K),
        |zeroSumCountReal (fun i x => if x ∈ gridMaskCell (gridMaskPoints ξ M) (t.val.2 i)
            then 1 else 0) - (corr M t p : ℝ)| ≤ ρ)
    (hcover : ∀ (n : ℕ) [NeZero n], N ≤ n → ∃ (ξ : Fin d → ZMod n) (M : GridBoxMask D H d),
      AdmissibleGridMask l r M ∧
      (maximumSize c n : ℝ) / n ≤ (gridMaskPoints ξ M).card / (n : ℝ) + δ ∧
      ∀ k, 3 ≤ k → k ≤ K → ∀ j : Fin k → Fin D, ListedArcs j →
        gridTupleDensity (gridMaskPoints ξ M) j ≤ γ / 4)
    (hrepair : ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ (ξ : Fin d → ZMod n) (M : GridBoxMask D H d),
      AdmissibleGridMask l r M →
      (∀ k, 3 ≤ k → k ≤ K → ∀ j : Fin k → Fin D, ListedArcs j →
        gridTupleDensity (gridMaskPoints ξ M) j < γ) →
      (gridMaskPoints ξ M).card / (n : ℝ) ≤ (maximumSize c n : ℝ) / n + δ) :
    ∃ models : Finset (Finset (AffineFreq d) × ℚ),
      (∀ t ∈ models, t.1 ⊆ tests) ∧
      (∀ n ≥ N, ∃ t ∈ models, (∃ ξ : Fin d → ZMod n, AffineFreq.pattern tests ξ = t.1) ∧
        (maximumSize c n : ℚ) / n ≤ t.2 + ε) ∧
      (∀ n ≥ N, ∀ t ∈ models, (∃ ξ : Fin d → ZMod n, AffineFreq.pattern tests ξ = t.1) →
        t.2 ≤ (maximumSize c n : ℚ) / n + ε) := by
  classical
  let masks := Finset.univ.filter (AdmissibleGridMask (D := D) (H := H) (d := d) l r)
  let queries := (Finset.univ : Finset ↥(gridPatterns D K))
  let density (n : ℕ) (hn : 0 < n) (ξ : Fin d → ZMod n) (M : GridBoxMask D H d) : ℝ := by
    letI : NeZero n := ⟨hn.ne'⟩
    exact (gridMaskPoints ξ M).card / (n : ℝ)
  let count (n : ℕ) (hn : 0 < n) (ξ : Fin d → ZMod n) (M : GridBoxMask D H d)
      (t : ↥(gridPatterns D K)) : ℝ := by
    letI : NeZero n := ⟨hn.ne'⟩
    exact gridTupleDensity (gridMaskPoints ξ M) t.val.2
  let value (n : ℕ) := (maximumSize c n : ℚ) / n
  exact exists_scored_mask_candidates masks queries tests
    (fun _ ξ => AffineFreq.pattern tests ξ) (fun _ _ => Finset.filter_subset ..)
    density count mean corr value ε hbudget hγ hργ hN
    (fun n hn M _ ξ => by
      let : NeZero n := ⟨(hN.trans_le hn).ne'⟩
      exact (hscores n ξ M).1)
    (fun n hn M _ ξ t _ => by
      let : NeZero n := ⟨(hN.trans_le hn).ne'⟩
      have hk : 0 < t.val.1 := lt_of_lt_of_le (by decide : 0 < 3)
        ((mem_gridPatterns t.val.2).mp t.property).1
      have h := (hscores n ξ M).2 t
      rw [zeroSumCount_indicator hk] at h
      simpa only [count, gridTupleDensity, zeroSumTuples] using h)
    (fun n hn => by
      let : NeZero n := ⟨(hN.trans_le hn).ne'⟩
      obtain ⟨ξ, M, hM, hden, hsmall⟩ := hcover n hn
      refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩, ξ, ?_, ?_⟩
      · simpa only [value, Rat.cast_div, Rat.cast_natCast] using hden
      · intro t _
        obtain ⟨hk, hK, hj⟩ := (mem_gridPatterns _).mp t.property
        exact hsmall _ hk hK t.val.2 hj)
    (fun n hn M hM ξ hsmall => by
      let : NeZero n := ⟨(hN.trans_le hn).ne'⟩
      have h := hrepair n hn ξ M (Finset.mem_filter.mp hM).2 (fun k hk hK j hj => by
        let t : ↥(gridPatterns D K) := ⟨⟨k, j⟩, (mem_gridPatterns j).mpr ⟨hk, hK, hj⟩⟩
        exact hsmall t (Finset.mem_univ _))
      simpa only [value, Rat.cast_div, Rat.cast_natCast] using h)

/-- Near-optimal masks with small tuple counts, together with repair of all
admissible masks below the threshold, give the required arithmetic table. -/
theorem gcd_table_of_grid_masks {D H d K l r N : ℕ} [NeZero D] [NeZero H]
    (c ε : ℚ) {δ γ : ℝ} (hmargin : δ < (ε : ℝ)) (hγ : 0 < γ) (hN : 0 < N)
    (hcover : ∀ (n : ℕ) [NeZero n], N ≤ n → ∃ (ξ : Fin d → ZMod n) (M : GridBoxMask D H d),
      AdmissibleGridMask l r M ∧
      (maximumSize c n : ℝ) / n ≤ (gridMaskPoints ξ M).card / (n : ℝ) + δ ∧
      ∀ k, 3 ≤ k → k ≤ K → ∀ j : Fin k → Fin D, ListedArcs j →
        gridTupleDensity (gridMaskPoints ξ M) j ≤ γ / 4)
    (hrepair : ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ (ξ : Fin d → ZMod n) (M : GridBoxMask D H d),
      AdmissibleGridMask l r M →
      (∀ k, 3 ≤ k → k ≤ K → ∀ j : Fin k → Fin D, ListedArcs j →
        gridTupleDensity (gridMaskPoints ξ M) j < γ) →
      (gridMaskPoints ξ M).card / (n : ℝ) ≤ (maximumSize c n : ℝ) / n + δ) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSize c n : ℚ) / n - table (n.gcd Q)| ≤ ε := by
  classical
  let ρ := min (((ε : ℝ) - δ) / 2) (γ / 8)
  have hρ : 0 < ρ := lt_min (half_pos (sub_pos.mpr hmargin)) (by positivity)
  have hbudget : δ + ρ ≤ (ε : ℝ) := by
    linarith only [(min_le_left (((ε : ℝ) - δ) / 2) (γ / 8) : ρ ≤ _), hmargin]
  obtain ⟨tests, mean, corr, hscores⟩ := exists_grid_mask_scores D H d K hρ
  obtain ⟨models, _, hmodels, hsound⟩ := exists_grid_scored_mask_candidates
    c ε hbudget hγ (min_le_right _ _) hN tests mean corr hscores hcover hrepair
  exact gcd_table_of_phase_scores c ε tests models hmodels hsound

end Erdos361
