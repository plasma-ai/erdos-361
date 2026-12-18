module

public import Erdos361.MaskStatisticsExpansion
public import Erdos361.MaskStatisticsRelations

/-!
# Polynomial statistics from affine zero tests

Once the polynomials on the phase torus are fixed, a single finite set of
integer affine rows determines all their means and zero-sum correlations.
Only the Boolean pattern of vanishing rows is used to evaluate the scores.
-/

@[expose] public section

namespace Erdos361

open Finset

/-- The torus has one coordinate for the integer location and one for each
free phase. The integer location contributes the constant in an affine row. -/
abbrev PhasePolynomial (d : ℕ) := AddMonoidAlgebra ℂ (Option (Fin d) → ℤ)

variable {d n : ℕ} [NeZero n]

/-- The support of a torus polynomial expressed as affine frequencies. -/
noncomputable def polynomialRows (p : PhasePolynomial d) : Finset (AffineFreq d) := by
  classical
  exact p.coeff.support.image AffineFreq.ofOptionWeights

/-- The mean retains precisely the terms whose individual frequencies vanish. -/
noncomputable def meanScore (p : PhasePolynomial d) (rows : Finset (AffineFreq d)) : ℂ := by
  classical
  exact ∑ t : p.coeff.support, if AffineFreq.ofOptionWeights t.val ∈ rows then p.coeff t else 0

/-- On the zero-sum constraint a product contributes precisely when its
frequencies agree in every slot. Each comparison is tested by a difference row. -/
noncomputable def correlationScore {κ : Type*} [Fintype κ]
    (p : κ → PhasePolynomial d) (j : κ) (rows : Finset (AffineFreq d)) : ℂ := by
  classical
  exact ∑ t : (i : κ) → (p i).coeff.support,
    if ∀ i, AffineFreq.ofOptionWeights (t i).val - AffineFreq.ofOptionWeights (t j).val ∈ rows
    then ∏ i, (p i).coeff (t i) else 0

/-- The exact cyclic mean agrees with the score on the vanishing rows. -/
theorem meanScore_eq (p : PhasePolynomial d) (tests : Finset (AffineFreq d))
    (hrows : polynomialRows p ⊆ tests) (η : Option (Fin d) → ZMod n) (hη : η none = 1) :
    (n : ℂ)⁻¹ * ∑ x, torusEval (fun i => ZMod.toAddCircle (η i * x)) p =
      meanScore p (AffineFreq.pattern tests (fun i => η (some i))) := by
  classical
  simp_rw [torusEval_cyclic]
  rw [mean_trigPolynomial]
  apply sum_congr rfl
  intro k _
  have hk : AffineFreq.ofOptionWeights k.val ∈ tests := hrows (mem_image_of_mem _ k.property)
  simp only [AffineFreq.mem_pattern, hk, true_and, AffineFreq.eval_ofOptionWeights _ η hη]

/-- The exact cyclic zero-sum count agrees with the score on the vanishing rows. -/
theorem correlationScore_eq {κ : Type*} [Fintype κ] (p : κ → PhasePolynomial d)
    (j : κ) (tests : Finset (AffineFreq d))
    (hrows : ∀ i, ∀ a ∈ polynomialRows (p i), ∀ b ∈ polynomialRows (p j), a - b ∈ tests)
    (η : Option (Fin d) → ZMod n) (hη : η none = 1) :
    zeroSumCount (fun i x => torusEval (fun h => ZMod.toAddCircle (η h * x)) (p i)) =
      correlationScore p j (AffineFreq.pattern tests (fun i => η (some i))) := by
  classical
  simp_rw [torusEval_cyclic]
  rw [zeroSumCount_trigPolynomial _ _ _ j]
  apply sum_congr rfl
  intro k _
  have hk (i : κ) :=
    hrows i _ (mem_image_of_mem AffineFreq.ofOptionWeights (k i).property)
      _ (mem_image_of_mem AffineFreq.ofOptionWeights (k j).property)
  simp only [AffineFreq.mem_pattern, hk, true_and, AffineFreq.eval_sub, sub_eq_zero,
    AffineFreq.eval_ofOptionWeights _ η hη]

/-- A common set of rows for any choice of factors from a fixed finite family. -/
noncomputable def momentRows {α : Type*} [Fintype α] (p : α → PhasePolynomial d) :
    Finset (AffineFreq d) := by
  classical
  let support := univ.biUnion fun i => polynomialRows (p i)
  exact support ∪ AffineFreq.comparisonTests support 0

theorem mem_momentRows {α : Type*} [Fintype α] (p : α → PhasePolynomial d)
    {i : α} {a : AffineFreq d} (ha : a ∈ polynomialRows (p i)) : a ∈ momentRows p := by
  classical
  exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, ha⟩)

theorem sub_mem_momentRows {α : Type*} [Fintype α] (p : α → PhasePolynomial d)
    {i j : α} {a b : AffineFreq d} (ha : a ∈ polynomialRows (p i))
    (hb : b ∈ polynomialRows (p j)) : a - b ∈ momentRows p := by
  classical
  exact mem_union_right _ (AffineFreq.sub_mem_comparisonTests _ 0
    (mem_biUnion.mpr ⟨i, mem_univ _, ha⟩) (mem_biUnion.mpr ⟨j, mem_univ _, hb⟩))

/-- The mean uses individual frequencies and correlations use their
differences, so the row bound is twice the polynomial frequency bound. -/
theorem momentRows_natAbs_le {α : Type*} [Fintype α] (p : α → PhasePolynomial d) {m : ℕ}
    (hp : ∀ a k, k ∈ (p a).coeff.support → ∀ i, (k i).natAbs ≤ m)
    {a : AffineFreq d} (ha : a ∈ momentRows p) :
    (∀ i, (a.1 i).natAbs ≤ 2 * m) ∧ a.2.natAbs ≤ 2 * m := by
  classical
  let support := univ.biUnion fun i => polynomialRows (p i)
  have hs (b : AffineFreq d) (hb : b ∈ support) :
      (∀ i, (b.1 i).natAbs ≤ m) ∧ b.2.natAbs ≤ m := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    exact ⟨fun j => hp i k hk (some j), hp i k hk none⟩
  change a ∈ support ∪ AffineFreq.comparisonTests support 0 at ha
  rcases mem_union.mp ha with ha | ha
  · exact ⟨fun j => (hs a ha).1 j |>.trans (by omega), (hs a ha).2.trans (by omega)⟩
  · have hdiff : a ∈ (support ×ˢ support).image (fun b => b.1 - b.2) := by
      simpa [AffineFreq.comparisonTests] using ha
    obtain ⟨⟨b, c⟩, hbc, rfl⟩ := mem_image.mp hdiff
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    have hfree (j : Fin d) : (b.1 j - c.1 j).natAbs ≤ 2 * m :=
      (Int.natAbs_sub_le _ _).trans (by have := (hs b hb).1 j; have := (hs c hc).1 j; omega)
    have hconst : (b.2 - c.2).natAbs ≤ 2 * m :=
      (Int.natAbs_sub_le _ _).trans (by have := (hs b hb).2; have := (hs c hc).2; omega)
    exact ⟨hfree, hconst⟩

end Erdos361
