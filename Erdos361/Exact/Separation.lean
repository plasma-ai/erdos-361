module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Separation by a dense upper interval

Every subset below the interval leaves a deficit outside the range
covered by distinct pairs in the interval.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A pair near the middle of the attainable range survives H holes.
The map to the larger member of a complementary pair is injective if
no distinct pair is present. Its upper endpoint depends on the target. -/
theorem exists_interval_pair {B : Finset ℕ} {u P H s : ℕ}
    (hB : B ⊆ Finset.Ioc u P) (hH : H = P - u - B.card)
    (hlo : 2 * (u + 1) + 2 * H + 1 ≤ s) (hhi : s ≤ 2 * P - 2 * H - 1) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x + y = s := by
  by_contra! hnone
  let slot (x : ℕ) := max x (s - x)
  have hmaps : Set.MapsTo slot B (Finset.Icc ((s + 1) / 2) (max P (s - u - 1))) := by
    intro x hx
    have hxP := Finset.mem_Ioc.mp (hB hx)
    change slot x ∈ Finset.Icc _ _
    rw [Finset.mem_Icc]
    dsimp [slot]
    omega
  have hinj : (B : Set ℕ).InjOn slot := by
    intro x hx y hy heq
    by_contra hne
    have hsum := hnone x hx y hy hne
    dsimp [slot] at heq
    omega
  have hbound := Finset.card_le_card_of_injOn slot hmaps hinj
  rw [Nat.card_Icc] at hbound
  omega

/-- A sum from the prefix cannot leave a deficit in the interval of pair sums. -/
theorem no_intermediate_sum {A S : Finset ℕ} {n u P H : ℕ}
    (ha : Avoids A n) (hS : S ⊆ A) (hu : ∀ x ∈ S, x ≤ u)
    (hH : H = P - u - (A ∩ Finset.Ioc u P).card)
    (hlo : 2 * (u + 1) + 2 * H + 1 ≤ n - ∑ x ∈ S, x)
    (hhi : n - (∑ x ∈ S, x) ≤ 2 * P - 2 * H - 1) : False := by
  obtain ⟨x, hx, y, hy, hne, hsum⟩ :=
    exists_interval_pair Finset.inter_subset_right hH hlo hhi
  obtain ⟨hxA, hxp⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyA, hyp⟩ := Finset.mem_inter.mp hy
  have hxS : x ∉ S := fun h => (Nat.not_lt_of_ge (hu x h)) (Finset.mem_Ioc.mp hxp).1
  have hyS : y ∉ S := fun h => (Nat.not_lt_of_ge (hu y h)) (Finset.mem_Ioc.mp hyp).1
  apply ha (insert x (insert y S))
    (Finset.mem_powerset.mpr (Finset.insert_subset hxA (Finset.insert_subset hyA hS)))
  rw [Finset.sum_insert (by simp [hne, hxS]), Finset.sum_insert hyS]
  omega

/-- In particular, no single term at most u may leave such a deficit. -/
theorem no_intermediate {A : Finset ℕ} {n u P H x : ℕ}
    (ha : Avoids A n) (hx : x ∈ A) (hu : x ≤ u)
    (hH : H = P - u - (A ∩ Finset.Ioc u P).card)
    (hlo : 2 * (u + 1) + 2 * H + 1 ≤ n - x)
    (hhi : n - x ≤ 2 * P - 2 * H - 1) : False := by
  apply no_intermediate_sum ha (Finset.singleton_subset_iff.mpr hx) _ hH
  · simpa using hlo
  · simpa using hhi
  · simpa using hu

end Erdos361.Reciprocal
