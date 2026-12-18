module

public import Erdos361.MaskStatisticsRelations
public import Erdos361.TableAssembly

public section

namespace Erdos361

/-- Interpret the phase pattern as a subset of the list's row indices. -/
noncomputable def phasePatternRows {d : ℕ} (tests p : Finset (AffineFreq d)) : Finset ↥tests := by
  classical
  exact tests.attach.filter fun i => i.val ∈ p

/-- Matrix feasibility for the row indices is equivalent to phase realizability. -/
theorem phase_pattern_iff_affine {d : ℕ} {tests p : Finset (AffineFreq d)}
    (hp : p ⊆ tests) (n : ℕ) :
    RealizesPattern (fun (i : ↥tests) => i.val.1) (fun i => -i.val.2) n
      (phasePatternRows tests p) ↔
      ∃ ξ : Fin d → ZMod n, AffineFreq.pattern tests ξ = p := by
  classical
  constructor
  · rintro ⟨ξ, heq⟩
    refine ⟨ξ, Finset.ext fun a => ?_⟩
    by_cases ha : a ∈ tests
    · have hi := heq ⟨a, ha⟩
      simpa [AffineFreq.mem_pattern, ha, phasePatternRows, AffineFreq.eval_eq_zero_iff]
        using hi.symm
    · have hap : a ∉ p := fun h => ha (hp h)
      simp [AffineFreq.mem_pattern, ha, hap]
  · rintro ⟨ξ, rfl⟩
    exact ⟨ξ, fun i => by simp [phasePatternRows, AffineFreq.mem_pattern,
      AffineFreq.eval_eq_zero_iff]⟩

/-- Apply the gcd-table construction to the finite affine-frequency tests used
by the Fourier estimates. The witnesses can vary with the modulus. -/
theorem gcd_table_of_phase_scores {d N : ℕ} (c ε : ℚ) (tests : Finset (AffineFreq d))
    (models : Finset (Finset (AffineFreq d) × ℚ))
    (hcover : ∀ n ≥ N, ∃ t ∈ models,
      (∃ ξ : Fin d → ZMod n, AffineFreq.pattern tests ξ = t.1) ∧
      (maximumSize c n : ℚ) / n ≤ t.2 + ε)
    (hrepair : ∀ n ≥ N, ∀ t ∈ models,
      (∃ ξ : Fin d → ZMod n, AffineFreq.pattern tests ξ = t.1) →
      t.2 ≤ (maximumSize c n : ℚ) / n + ε) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSize c n : ℚ) / n - table (n.gcd Q)| ≤ ε := by
  classical
  let A : Matrix (↥tests) (Fin d) ℤ := fun i => i.val.1
  let w : ↥tests → ℤ := fun i => -i.val.2
  let restrict (p : Finset (AffineFreq d)) := phasePatternRows tests p
  have hpattern (n : ℕ) (p : Finset (AffineFreq d)) (hp : p ⊆ tests) :
      RealizesPattern A w n (restrict p) ↔ ∃ ξ : Fin d → ZMod n, AffineFreq.pattern tests ξ = p :=
    phase_pattern_iff_affine hp n
  let valid := models.filter fun t => t.1 ⊆ tests
  let encode (t : Finset (AffineFreq d) × ℚ) := (restrict t.1, t.2)
  apply gcd_table_of_scored_patterns A w c ε (valid.image encode) (N := N)
  · intro n hn
    obtain ⟨t, ht, ⟨ξ, hξ⟩, hscore⟩ := hcover n hn
    have hsub : t.1 ⊆ tests := by
      rw [← hξ]
      exact Finset.filter_subset _ _
    have ht' : t ∈ valid := Finset.mem_filter.mpr ⟨ht, hsub⟩
    exact ⟨encode t, Finset.mem_image_of_mem encode ht',
      (hpattern n t.1 hsub).mpr ⟨ξ, hξ⟩, hscore⟩
  · intro n hn t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hs', hsub⟩ := Finset.mem_filter.mp hs
    exact fun hreal => hrepair n hn s hs' ((hpattern n s.1 hsub).mp hreal)

end Erdos361
