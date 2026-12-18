module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace Erdos361

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Sources of the deleted edges with a given difference label. -/
def deletedSources (D : Finset (G × G)) (a : G) : Finset G :=
  Finset.univ.filter fun t => (t, t + a) ∈ D

/-- Labels for which at least a `1/k` fraction of the translates were deleted. -/
def heavyLabels (k : ℕ) (D : Finset (G × G)) : Finset G :=
  Finset.univ.filter fun a => Fintype.card G ≤ k * (deletedSources D a).card

/-- Partitioning the deleted edges by their differences accounts for every edge once. -/
theorem sum_card_deletedSources (D : Finset (G × G)) :
    ∑ a : G, (deletedSources D a).card = D.card := by
  calc
    _ = ∑ a : G, (D.filter fun e => e.2 - e.1 = a).card := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.card_bij (fun t _ => (t, t + a))
      · intro t ht
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2, by simp⟩
      · intro _ _ _ _ h
        exact congrArg Prod.fst h
      · rintro ⟨x, y⟩ h
        obtain ⟨he, ha⟩ := Finset.mem_filter.mp h
        change y - x = a at ha
        have hxy : x + a = y := by rw [← ha, add_sub_cancel]
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hxy] using he⟩,
          by simp [hxy]⟩
    _ = D.card := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter D Finset.univ
        (fun e : G × G => e.2 - e.1)

/-- Heavy labels cost at most `k` times the deleted edge density. -/
theorem card_heavyLabels_mul_le (k : ℕ) (D : Finset (G × G)) :
    (heavyLabels k D).card * Fintype.card G ≤ k * D.card := by
  calc
    _ = ∑ _a ∈ heavyLabels k D, Fintype.card G := by simp
    _ ≤ ∑ a ∈ heavyLabels k D, k * (deletedSources D a).card := by
      exact Finset.sum_le_sum fun _ h => (Finset.mem_filter.mp h).2
    _ ≤ ∑ a : G, k * (deletedSources D a).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
    _ = k * D.card := by rw [← Finset.mul_sum, sum_card_deletedSources]

/-- A cyclic configuration with no heavy label admits a single translate that
avoids the deleted edges at every layer. -/
theorem exists_clean_translate {k : ℕ} (D : Fin k → Finset (G × G)) (s a : Fin k → G)
    (hlight : ∀ i, a i ∉ heavyLabels k (D i)) :
    ∃ t : G, ∀ i, (s i + t, s i + t + a i) ∉ D i := by
  cases k with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ k =>
    let bad (i : Fin (k + 1)) := Finset.univ.filter fun t =>
      (s i + t, s i + t + a i) ∈ D i
    have hcard (i : Fin (k + 1)) : (bad i).card = (deletedSources (D i) (a i)).card := by
      apply Finset.card_bij (fun t _ => s i + t)
      · intro t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
      · intro _ _ _ _ h
        exact add_left_cancel h
      · intro u hu
        have hu' := (Finset.mem_filter.mp hu).2
        refine ⟨u - s i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [add_sub_cancel] using hu'
        · exact add_sub_cancel _ _
    have hlt (i : Fin (k + 1)) : (k + 1) * (bad i).card < Fintype.card G := by
      rw [hcard]
      exact lt_of_not_ge fun h => hlight i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
    rw [← Finset.mul_sum] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hsmall := Finset.card_biUnion_le (s := Finset.univ) (t := bad)
    have hproper : (Finset.univ.biUnion bad).card < Fintype.card G :=
      hsmall.trans_lt (Nat.lt_of_mul_lt_mul_left hsum)
    by_contra! h
    have huniv : Finset.univ.biUnion bad = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro t
      obtain ⟨i, hi⟩ := h t
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    simp [huniv] at hproper

end Erdos361
