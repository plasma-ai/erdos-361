module

public import Erdos361.PhaseTable

/-!
# Score tables with an explicit period and cutoff

The proof only needs a common bound on the number and entries of the affine
tests. The score coefficients can still be chosen inside the proof.
-/

@[expose] public section

namespace Erdos361

/-- Assemble a table using the period and cutoff for bounded affine tests. -/
theorem table_of_bounded_phase_scores {d N rows L : ℕ} (c ε : ℚ)
    (tests : Finset (AffineFreq d)) (models : Finset (Finset (AffineFreq d) × ℚ))
    (hrows : tests.card ≤ rows)
    (htests : ∀ a ∈ tests, (∀ i, (a.1 i).natAbs ≤ L) ∧ a.2.natAbs ≤ L)
    (hmodels : ∀ t ∈ models, t.1 ⊆ tests)
    (hcover : ∀ n ≥ N, ∃ t ∈ models,
      (∃ ξ : Fin d → ZMod n, AffineFreq.pattern tests ξ = t.1) ∧
      (maximumSize c n : ℚ) / n ≤ t.2 + ε)
    (hrepair : ∀ n ≥ N, ∀ t ∈ models,
      (∃ ξ : Fin d → ZMod n, AffineFreq.pattern tests ξ = t.1) →
      t.2 ≤ (maximumSize c n : ℚ) / n + ε) :
    ∃ table : ℕ → ℚ, ∀ n ≥ max N (affinePatternCutoff rows d L),
      |(maximumSize c n : ℚ) / n - table (n.gcd (affinePatternPeriod d L))| ≤ ε := by
  let A : Matrix ↥tests (Fin d) ℤ := fun i => i.val.1
  let w : ↥tests → ℤ := fun i => -i.val.2
  obtain ⟨feasible, hstable⟩ := bounded_affine_pattern_feasibility A w rows d L
    (by simpa using hrows) (by simp)
    (fun i j => (htests i.val i.property).1 j)
    (fun i => by simpa [w] using (htests i.val i.property).2)
  refine table_of_stable_scores models Prod.snd
    (fun n t => ∃ ξ : Fin d → ZMod n, AffineFreq.pattern tests ξ = t.1)
    (fun g t => feasible (phasePatternRows tests t.1) g)
    (fun n => (maximumSize c n : ℚ) / n) ε ?_ ?_ ?_
  · intro n hn t ht
    exact (phase_pattern_iff_affine (hmodels t ht) n).symm.trans
      (hstable n ((le_max_right _ _).trans hn) (phasePatternRows tests t.1))
  · exact fun n hn => hcover n ((le_max_left _ _).trans hn)
  · exact fun n hn => hrepair n ((le_max_left _ _).trans hn)

end Erdos361
