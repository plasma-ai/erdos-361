module

public import Erdos361.CycleRemoval
public import Erdos361.CycleTransfer

public section

namespace Erdos361

/-- For a fixed length, the removal threshold is uniform over all finite
abelian groups. Each coordinate admits its own deletion set. -/
theorem finite_abelian_arithmetic_removal {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : Type*) [AddCommGroup G] [Fintype G]
      (A : Fin k → Finset G),
      ((zeroSumTuples A).card : ℝ) < δ * (Fintype.card G : ℝ) ^ (k - 1) →
      ∃ D : Fin k → Finset G, (∀ i, ((D i).card : ℝ) ≤ ε * Fintype.card G) ∧
        ∀ x : Fin k → G, (∀ i, x i ∈ A i ∧ x i ∉ D i) → (∑ i, x i) ≠ 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  obtain ⟨δ, hδ, hgraph⟩ := layered_cycle_removal hk (div_pos hε hk')
  exact ⟨δ, hδ, fun G _ _ A => arithmetic_removal_of_layered_cycle_removal (hgraph G) A⟩

/-- Uniform arithmetic removal for all cyclic moduli and all lengths from 3
through `K`. The threshold depends only on `K` and the allowed deletion density. -/
theorem uniform_arithmetic_removal (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k, 3 ≤ k → k ≤ K → ∀ (n : ℕ) [NeZero n]
      (A : Fin k → Finset (ZMod n)),
      ((zeroSumTuples A).card : ℝ) < γ * (n : ℝ) ^ (k - 1) →
      ∃ D : Fin k → Finset (ZMod n), (∀ i, ((D i).card : ℝ) ≤ ε * n) ∧
        ∀ x : Fin k → ZMod n, (∀ i, x i ∈ A i ∧ x i ∉ D i) → (∑ i, x i) ≠ 0 := by
  apply uniform_arithmetic_removal_of_layered_cycle_removal K hε
  intro k _ hk _ η hη
  obtain ⟨δ, hδ, hrem⟩ := layered_cycle_removal hk hη
  exact ⟨δ, hδ, fun n _ => hrem (ZMod n)⟩

end Erdos361
