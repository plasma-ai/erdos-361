module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Rational scores for admissible masks

The candidate list contains the mask densities estimated from each possible
relation pattern. A candidate is admitted when all its estimated modular
counts are at most half the removal threshold.
-/

public section

namespace Erdos361

/-- The same finite list of scores covers the normalized extremum at every
large modulus. Conversely, each realizable candidate has a score within the
repair budget above the extremum. The pattern type can be the finite subsets
of affine frequency tests, with realizability given by a choice of phases. -/
theorem exists_scored_mask_candidates {μ τ ι : Type*} {Phase : ℕ → Type*}
    (masks : Finset μ) (queries : Finset τ) (tests : Finset ι)
    (pattern : (n : ℕ) → Phase n → Finset ι)
    (hpattern : ∀ n ξ, pattern n ξ ⊆ tests)
    (density : (n : ℕ) → 0 < n → Phase n → μ → ℝ)
    (count : (n : ℕ) → 0 < n → Phase n → μ → τ → ℝ)
    (meanScore : μ → Finset ι → ℚ) (countScore : μ → τ → Finset ι → ℚ)
    (value : ℕ → ℚ) (ε : ℚ) {δ ρ γ : ℝ} (hbudget : δ + ρ ≤ (ε : ℝ))
    (hγ : 0 < γ) (hρ : ρ ≤ γ / 8) {N : ℕ} (hN : 0 < N)
    (hmean : ∀ n (hn : N ≤ n), ∀ m ∈ masks, ∀ ξ,
      |density n (hN.trans_le hn) ξ m - meanScore m (pattern n ξ)| ≤ ρ)
    (hcount : ∀ n (hn : N ≤ n), ∀ m ∈ masks, ∀ ξ, ∀ i ∈ queries,
      |count n (hN.trans_le hn) ξ m i - countScore m i (pattern n ξ)| ≤ ρ)
    (hcover : ∀ n (hn : N ≤ n), ∃ m ∈ masks, ∃ ξ,
      (value n : ℝ) ≤ density n (hN.trans_le hn) ξ m + δ ∧
      ∀ i ∈ queries, count n (hN.trans_le hn) ξ m i ≤ γ / 4)
    (hrepair : ∀ n (hn : N ≤ n), ∀ m ∈ masks, ∀ ξ,
      (∀ i ∈ queries, count n (hN.trans_le hn) ξ m i < γ) →
      density n (hN.trans_le hn) ξ m ≤ value n + δ) :
    ∃ candidates : Finset (Finset ι × ℚ),
      (∀ t ∈ candidates, t.1 ⊆ tests) ∧
      (∀ n ≥ N, ∃ t ∈ candidates, (∃ ξ, pattern n ξ = t.1) ∧ value n ≤ t.2 + ε) ∧
      (∀ n ≥ N, ∀ t ∈ candidates, (∃ ξ, pattern n ξ = t.1) → t.2 ≤ value n + ε) := by
  classical
  let accepted := (masks ×ˢ tests.powerset).filter fun ms =>
    ∀ i ∈ queries, (countScore ms.1 i ms.2 : ℝ) ≤ γ / 2
  let key (ms : μ × Finset ι) : Finset ι × ℚ := (ms.2, meanScore ms.1 ms.2)
  refine ⟨accepted.image key, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨ms, hms, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hms).1).2
  · intro n hn
    obtain ⟨m, hm, ξ, hdense, hsparse⟩ := hcover n hn
    let p := pattern n ξ
    have hpass : (m, p) ∈ accepted := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hm, Finset.mem_powerset.mpr (hpattern n ξ)⟩, ?_⟩
      intro i hi
      change (countScore m i (pattern n ξ) : ℝ) ≤ γ / 2
      linarith only [(abs_le.mp (hcount n hn m hm ξ i hi)).1, hsparse i hi, hρ, hγ]
    refine ⟨key (m, p), Finset.mem_image.mpr ⟨(m, p), hpass, rfl⟩, ⟨ξ, rfl⟩, ?_⟩
    change value n ≤ meanScore m (pattern n ξ) + ε
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_add]
    linarith only [hdense, (abs_le.mp (hmean n hn m hm ξ)).2, hbudget]
  · intro n hn t ht hreal
    obtain ⟨⟨m, p⟩, hacc, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ξ, hξ⟩ := hreal
    change pattern n ξ = p at hξ
    subst p
    obtain ⟨hms, hpass⟩ := Finset.mem_filter.mp hacc
    have hm := (Finset.mem_product.mp hms).1
    have hsparse (i) (hi : i ∈ queries) : count n (hN.trans_le hn) ξ m i < γ := by
      have hscore : (countScore m i (pattern n ξ) : ℝ) ≤ γ / 2 := hpass i hi
      linarith only [(abs_le.mp (hcount n hn m hm ξ i hi)).2, hscore, hρ, hγ]
    change meanScore m (pattern n ξ) ≤ value n + ε
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_add]
    linarith only [hrepair n hn m hm ξ hsparse, (abs_le.mp (hmean n hn m hm ξ)).1, hbudget]

end Erdos361
