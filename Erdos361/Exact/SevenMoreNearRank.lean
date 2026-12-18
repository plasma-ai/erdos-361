module

public import Erdos361.Exact.SevenMoreRank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Costs of repeated labels on the order-seven ramp

The last six sites of slack in a progression give an upper bound
on the sixth smallest term. A choice of labels adding to six modulo
seven must cost almost the full target.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The extra 42 accounts for six representatives and rounding. -/
def sevenMoreLimit (N : ℕ) (X : Finset ℕ) : ℕ := N + 42 - 7 * X.card

theorem seven_more_near_rank {C : Finset ℕ} {N n j m : ℕ} (hC : C ⊆ Icc 1 N)
    (hm : m ≤ 6) (hc : m ≤ (sevenMoreClass C n j).card) :
    m ≤ ((sevenMoreClass C n j).filter (· ≤ sevenMoreLimit N (sevenMoreClass C n j))).card := by
  let X := sevenMoreClass C n j
  let u := sevenMoreLimit N X
  let T := X.filter (fun x => ¬ x ≤ u)
  have hsum : (X.filter (· ≤ u)).card + T.card = X.card :=
    X.card_filter_add_card_filter_not _
  change m ≤ X.card at hc
  change m ≤ (X.filter (· ≤ u)).card
  by_cases h : T.card = 0
  · omega
  have hT (x : ℕ) (hx : x ∈ T) : u < x ∧ x ≤ N ∧ 7 ∣ x + j * n := by
    obtain ⟨hxX, hu⟩ := mem_filter.mp hx
    obtain ⟨hxC, hd⟩ := mem_filter.mp hxX
    exact ⟨lt_of_not_ge hu, (mem_Icc.mp (hC hxC)).2, hd⟩
  have hmaps : Set.MapsTo (fun x => (N - x) / 7) T (range ((N + 6 - u) / 7)) := by
    intro x hx
    obtain ⟨_, _, _⟩ := hT x hx
    apply mem_range.mpr
    dsimp
    omega
  have hinj : Set.InjOn (fun x => (N - x) / 7) T := by
    intro x hx y hy he
    obtain ⟨_, _, _⟩ := hT x hx
    obtain ⟨_, _, _⟩ := hT y hy
    dsimp at he
    omega
  have hcard := card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at hcard
  have : u = N + 42 - 7 * X.card := rfl
  omega

private theorem seven_more_near_pick {C : Finset ℕ} {N n j m : ℕ} (hC : C ⊆ Icc 1 N)
    (hm : m ≤ 6) (hc : m ≤ (sevenMoreClass C n j).card) :
    ∃ B ⊆ C, (∀ x ∈ B, 7 ∣ x + j * n) ∧ 7 ∣ (∑ b ∈ B, b) + m * j * n ∧
      (∑ b ∈ B, b) ≤ m * sevenMoreLimit N (sevenMoreClass C n j) := by
  obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq (seven_more_near_rank hC hm hc)
  have hsub : B ⊆ sevenMoreClass C n j := hB.trans (filter_subset _ _)
  have hj (x : ℕ) (hx : x ∈ B) : 7 ∣ x + j * n := (mem_filter.mp (hsub hx)).2
  refine ⟨B, hsub.trans (filter_subset _ _), hj, ?_, ?_⟩
  · have hs : 7 ∣ ∑ b ∈ B, (b + j * n) := dvd_sum hj
    rwa [sum_add_distrib, sum_const, smul_eq_mul, hcard, ← Nat.mul_assoc] at hs
  · simpa only [smul_eq_mul, hcard] using sum_le_card_nsmul B (fun b => b)
      (sevenMoreLimit N (sevenMoreClass C n j)) (fun b hb => (mem_filter.mp (hB hb)).2)

/-- A single repeated class can reach the target residue. -/
theorem seven_more_near_single {C : Finset ℕ} {N n j m : ℕ}
    (hC : C ⊆ Icc 1 N)
    (hhit : ∀ B ⊆ C, 7 ∣ (∑ b ∈ B, b) + 6 * n → 9999 * n < 10000 * (∑ b ∈ B, b))
    (hm : m ≤ 6) (hmod : 7 ∣ m * j + 1) (hc : m ≤ (sevenMoreClass C n j).card) :
    9999 * n < 10000 * (m * sevenMoreLimit N (sevenMoreClass C n j)) := by
  obtain ⟨B, hb, _, hd, hs⟩ := seven_more_near_pick hC hm hc
  have hmn := dvd_mul_of_dvd_left hmod n
  rw [Nat.succ_mul] at hmn
  exact (hhit B hb (by omega)).trans_le (Nat.mul_le_mul_left _ hs)

/-- A term of a different class can be joined to the repeated terms
without using any term twice. -/
theorem seven_more_near_mixed {C : Finset ℕ} {N n j k m : ℕ}
    (hC : C ⊆ Icc 1 N)
    (hhit : ∀ B ⊆ C, 7 ∣ (∑ b ∈ B, b) + 6 * n → 9999 * n < 10000 * (∑ b ∈ B, b))
    (hm : m ≤ 6) (hmod : 7 ∣ m * j + k + 1)
    (hsep : ∀ x : ℕ, 7 ∣ x + j * n → ¬ 7 ∣ x + k * n)
    (hc : m ≤ (sevenMoreClass C n j).card) (hk : 1 ≤ (sevenMoreClass C n k).card) :
    9999 * n < 10000 * (m * sevenMoreLimit N (sevenMoreClass C n j) +
      sevenMoreLimit N (sevenMoreClass C n k)) := by
  obtain ⟨B, hb, hj, hd, hs⟩ := seven_more_near_pick hC hm hc
  obtain ⟨x, hx⟩ := card_pos.mp (seven_more_near_rank hC (by decide) hk)
  obtain ⟨hxk, hxu⟩ := mem_filter.mp hx
  obtain ⟨hxC, hxd⟩ := mem_filter.mp hxk
  have hnot : x ∉ B := fun hxB => hsep x (hj x hxB) hxd
  have hmn := dvd_mul_of_dvd_left hmod n
  rw [Nat.succ_mul, Nat.add_mul] at hmn
  have h := hhit (insert x B) (insert_subset hxC hb)
  rw [sum_insert hnot] at h
  have := h (by omega)
  omega

end Erdos361.Reciprocal
