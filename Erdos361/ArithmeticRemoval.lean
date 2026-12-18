module

public import Erdos361.Trimming
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Erdos361

/-- Simultaneous modular removal for the list of arc patterns. Each position
has a deletion set of size at most `budget`. Deleting their union costs at most
the sum of these budgets, even when the same arc occurs more than once. -/
theorem exists_avoiding_of_pattern_deletions {ι : Type*} {n t : ℕ} (hn : 0 < n)
    (A : Finset ℕ) (hinterval : ∀ a ∈ A, t < a ∧ a < n)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a + b ≠ n)
    (color : ℕ → ι) (cell : ι → Finset (ZMod n))
    (hcell : ∀ a ∈ A, (a : ZMod n) ∈ cell (color a))
    (patterns : Finset ((k : ℕ) × (Fin k → ι)))
    (hlisted : ∀ {k : ℕ}, 3 ≤ k → k ≤ n / (t + 1) → ∀ x : Fin k → ℕ,
      (∀ j, x j ∈ A) → (∑ j, x j) = n → ⟨k, color ∘ x⟩ ∈ patterns)
    (budget : ℕ)
    (hlocal : ∀ p : patterns, ∃ D : Fin p.val.1 → Finset (ZMod n),
      (∀ j, (D j).card ≤ budget) ∧ ∀ x : Fin p.val.1 → ZMod n,
        (∀ j, x j ∈ cell (p.val.2 j) ∧ x j ∉ D j) → (∑ j, x j) ≠ 0) :
    ∃ A' ⊆ A, Avoids A' n ∧ A.card ≤ A'.card + (∑ p : patterns, p.val.1) * budget := by
  classical
  choose D hsize hclean using hlocal
  let removed := Finset.univ.biUnion fun p : patterns => Finset.univ.biUnion (D p)
  let A' := A \ removed.image ZMod.val
  have hsub : A' ⊆ A := Finset.sdiff_subset
  refine ⟨A', hsub, ?_, ?_⟩
  · intro B hB hsum
    have hBA' := Finset.mem_powerset.mp hB
    have hBA := hBA'.trans hsub
    have hk : 3 ≤ B.card := by
      by_contra! hfew
      have hc : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
      rcases hc with h | h | h
      · obtain rfl := Finset.card_eq_zero.mp h
        exact hn.ne (by simpa using hsum)
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
        simpa using (hinterval a (hBA (by simp))).2.ne (by simpa using hsum)
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
        exact hpair a (hBA (by simp)) b (hBA (by simp)) hab (by simpa [hab] using hsum)
    let x := B.orderEmbOfFin rfl
    have hx (j) : x j ∈ B := B.orderEmbOfFin_mem rfl j
    have htotal : (∑ j, x j) = n := by
      calc
        (∑ j, x j) = ∑ b ∈ Finset.univ.map x.toEmbedding, b := (Finset.sum_map Finset.univ x.toEmbedding id).symm
        _ = n := by simpa [x] using hsum
    have hbound := card_le_of_sum_eq (fun a ha => (hinterval a (hBA ha)).1) hsum
    let p : patterns := ⟨⟨B.card, color ∘ x⟩,
      hlisted hk hbound x (fun j => hBA (hx j)) htotal⟩
    apply hclean p (fun j => (x j : ZMod n))
    · intro j
      refine ⟨hcell _ (hBA (hx j)), ?_⟩
      intro hj
      have hrem : (x j : ZMod n) ∈ removed := Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_univ p, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩⟩
      exact (Finset.mem_sdiff.mp (hBA' (hx j))).2 (Finset.mem_image.mpr
        ⟨_, hrem, ZMod.val_natCast_of_lt (hinterval _ (hBA (hx j))).2⟩)
    · rw [← Nat.cast_sum, htotal, ZMod.natCast_self]
  · have hremoved : removed.card ≤ (∑ p : patterns, p.val.1) * budget := by
      calc
        removed.card ≤ ∑ p : patterns, (Finset.univ.biUnion (D p)).card := Finset.card_biUnion_le
        _ ≤ ∑ p : patterns, ∑ j, (D p j).card := Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ p : patterns, ∑ _ : Fin p.val.1, budget := Finset.sum_le_sum fun p _ =>
          Finset.sum_le_sum fun j _ => hsize p j
        _ = _ := by simp [Finset.sum_mul]
    exact Finset.card_le_card_sdiff_add_card.trans <|
      Nat.add_le_add_left (Finset.card_image_le.trans hremoved) _

end Erdos361
