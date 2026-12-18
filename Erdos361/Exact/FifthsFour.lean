module

public import Erdos361.Exact.FourCount
import all Erdos361.Exact.FourCount
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The order-four maximizers

Equality requires every multiple of four and exactly one representative
of each odd class. Both representatives may be chosen freely.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

theorem fifths_four {n N : ℕ} {A : Finset ℕ} (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n)
    (hl : n ≤ 4 * N) (hu : 20 * N ≤ 9 * n) (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hd : FourDense N n A) (hs : N / 4 + 2 ≤ A.card) :
    ∃ x y : ℕ, x % 4 = 1 ∧ y % 4 = 3 ∧ A = insert x (insert y (multiplesInInterval N 4)) := by
  let M := multiplesInInterval N 4
  let D := A \ M
  have hinfo {x : ℕ} (hx : x ∈ D) : x ∈ A ∧ x ≤ N ∧ (x % 4 = 1 ∨ x % 4 = 3) := by
    obtain ⟨hxA, hx4⟩ := mem_sdiff.mp hx
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp (hA hxA)
    refine ⟨hxA, hxN, four_odd h2 h4 hl hu ha hd hxA hxN (fun h => hx4 ?_)⟩
    exact mem_image.mpr ⟨x / 4, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hinj {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (he : x % 4 = y % 4) : x = y := by
    obtain ⟨hxA, hxN, hx4⟩ := hinfo hx
    obtain ⟨hyA, hyN, _⟩ := hinfo hy
    by_contra hne
    exact four_pair hl ha hd hxA hyA hne (by omega) (mem_sdiff.mp hy).2 (by omega) (by omega)
  have hcount : D.card + (A ∩ M).card = A.card := card_sdiff_add_card_inter _ _
  have hsub : A ∩ M ⊆ M := inter_subset_right
  have hm : M.card = N / 4 := multiplesInInterval_card N (by decide : 0 < 4)
  have := card_le_card hsub
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < D.card)
  have hne : x % 4 ≠ y % 4 := fun h => hxy (hinj hx hy h)
  have hx4 := (hinfo hx).2.2
  have hy4 := (hinfo hy).2.2
  have he : D = {x, y} := by
    refine Subset.antisymm ?_ (insert_subset hx (singleton_subset_iff.mpr hy))
    intro z hz
    have := (hinfo hz).2.2
    rw [mem_insert, mem_singleton]
    by_cases h : z % 4 = x % 4
    · exact Or.inl (hinj hz hx h)
    · exact Or.inr (hinj hz hy (by omega))
  have hcard : D.card = 2 := card_eq_two.mpr ⟨x, y, hxy, he⟩
  have hfull := eq_of_subset_of_card_le hsub (by omega)
  have hform : D ∪ (A ∩ M) = A := sdiff_union_inter _ _
  rw [he, hfull, insert_union, singleton_union] at hform
  rcases hx4 with h | h
  · exact ⟨x, y, h, by omega, hform.symm⟩
  · exact ⟨y, x, by omega, h, hform.symm.trans (insert_comm _ _ _)⟩

theorem fifths_four_witness {n N x y : ℕ} (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n)
    (hx : x % 4 = 1) (hy : y % 4 = 3) (hxN : x ≤ N) (hyN : y ≤ N) :
    let A := insert x (insert y (multiplesInInterval N 4))
    A ⊆ Icc 1 N ∧ Avoids A n ∧ A.card = N / 4 + 2 := by
  have hm {z : ℕ} (hz : z ∈ multiplesInInterval N 4) : 4 ∣ z := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact dvd_mul_right 4 i
  refine ⟨insert_subset (mem_Icc.mpr ⟨by omega, hxN⟩)
    (insert_subset (mem_Icc.mpr ⟨by omega, hyN⟩)
      (multiplesInInterval_subset N (by decide))), ?_, ?_⟩
  · intro B hB hsum
    have herase (C : Finset ℕ) (z : ℕ) :
        ∑ t ∈ C, t = (∑ t ∈ C.erase z, t) + if z ∈ C then z else 0 := by
      split
      · exact (sum_erase_add C _ ‹z ∈ C›).symm
      · rw [erase_eq_of_notMem ‹z ∉ C›, add_zero]
    have hd : 4 ∣ ∑ t ∈ (B.erase x).erase y, t := by
      apply dvd_sum
      intro z hz
      obtain ⟨hzy, hz⟩ := mem_erase.mp hz
      obtain ⟨hzx, hz⟩ := mem_erase.mp hz
      have h := (mem_insert.mp (mem_powerset.mp hB hz)).resolve_left hzx
      exact hm ((mem_insert.mp h).resolve_left hzy)
    rw [herase B x, herase (B.erase x) y] at hsum
    split_ifs at hsum <;> omega
  · have hxm : x ∉ multiplesInInterval N 4 := fun h => by have := hm h; omega
    have hym : y ∉ multiplesInInterval N 4 := fun h => by have := hm h; omega
    rw [card_insert_of_notMem (by simp [hxm, show x ≠ y by omega]),
      card_insert_of_notMem hym, multiplesInInterval_card N (by decide : 0 < 4)]

end Erdos361.Reciprocal
