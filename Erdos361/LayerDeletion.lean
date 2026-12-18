module

public import Erdos361.CycleRemovalStatement
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

public section

namespace Erdos361

/-- Delete all lost edges and all pairs touching a bad endpoint. The two endpoint costs and the
lost-edge cost give a budget in each layer, and the remaining graph has no layered cycle. -/
theorem layered_removal_of_clean {k : ℕ} [NeZero k] {V : Type*} [Fintype V]
    (edges loss : Fin k → Finset (V × V)) (bad : Fin k → Finset V)
    {η e t : ℝ} (hbudget : e * (k : ℝ) ^ 2 + 2 * t * k ≤ η)
    (hloss : ∀ i, ((loss i).card : ℝ) ≤ e * ((k : ℝ) * Fintype.card V) ^ 2)
    (hbad : ∀ i, ((bad i).card : ℝ) ≤ t * ((k : ℝ) * Fintype.card V))
    (hfree : ∀ v ∈ layeredCycles edges,
      (∀ i, (v i, v (i + 1)) ∉ loss i) → (∀ i, v i ∉ bad i) → False) :
    ∃ D : Fin k → Finset (V × V),
      (∀ i, ((D i).card : ℝ) ≤ η * (Fintype.card V : ℝ) ^ 2) ∧
      ∀ v ∈ layeredCycles edges, ∃ i, (v i, v (i + 1)) ∈ D i := by
  classical
  let D (i : Fin k) := loss i ∪ (bad i ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ bad (i + 1))
  refine ⟨D, ?_, ?_⟩
  · intro i
    have hcard : (D i).card ≤ (loss i).card + (bad i).card * Fintype.card V +
        Fintype.card V * (bad (i + 1)).card := by
      apply (Finset.card_union_le _ _).trans
      simpa using Nat.add_le_add_right (Finset.card_union_le (loss i) (bad i ×ˢ Finset.univ))
        ((Finset.univ ×ˢ bad (i + 1) : Finset (V × V)).card)
    set n := (Fintype.card V : ℝ)
    have hn : 0 ≤ n := Nat.cast_nonneg _
    calc
      ((D i).card : ℝ) ≤ (loss i).card + (bad i).card * n + n * (bad (i + 1)).card := by
        dsimp [n]
        exact_mod_cast hcard
      _ ≤ e * (k * n) ^ 2 + t * (k * n) * n + n * (t * (k * n)) :=
        add_le_add (add_le_add (hloss i) (mul_le_mul_of_nonneg_right (hbad i) hn))
          (mul_le_mul_of_nonneg_left (hbad (i + 1)) hn)
      _ = (e * (k : ℝ) ^ 2 + 2 * t * k) * n ^ 2 := by ring
      _ ≤ η * n ^ 2 := mul_le_mul_of_nonneg_right hbudget (sq_nonneg _)
  · intro v hv
    by_contra! h
    apply hfree v hv
    · intro i hi
      exact h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
    · intro i hi
      exact h i (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)))

end Erdos361
