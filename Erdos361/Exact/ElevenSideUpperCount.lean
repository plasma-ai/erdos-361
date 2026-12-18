module

public import Erdos361.Exact.ElevenRampDefs
public import Erdos361.Exact.FinalSwitchFloors
import Erdos361.Exact.ElevenRampEdge
import Erdos361.Exact.ElevenRampRank
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Active classes away from the order-eleven boundary -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The zero class has no excess. The remaining labels account for
all sites when the next threshold lies above the cutoff. -/
private theorem eleven_side_total {v M m D : ℕ} {A : Finset ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hA : A ⊆ Icc 1 M) (hM : M + D < (m + 1) * v)
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * v [MOD 11] → j * v ≤ y + D) :
    (A.card : ℤ) ≤ finalRampCount 11 m M (10 * v) +
      ∑ i ∈ range m, elevenExcess A v M (i + 1) := by
  have hsub : A ⊆ multiplesInInterval M 11 ∪
      (range m).biUnion (fun i => elevenClass A v (i + 1)) := by
    intro x hx
    obtain ⟨hx1, hxM⟩ := mem_Icc.mp (hA hx)
    obtain ⟨j, hj, hm⟩ := eleven_label h11 x
    have hjm : j ≤ m := by
      by_contra! h
      have := Nat.mul_le_mul_right v (show m + 1 ≤ j from h)
      have := hedge x hx j hj hm
      omega
    cases j with
    | zero =>
      rw [Nat.zero_mul] at hm
      have hd := Nat.modEq_zero_iff_dvd.mp hm
      exact mem_union_left _ (mem_image.mpr
        ⟨x / 11, mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mul_div_cancel' hd⟩)
    | succ j =>
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨j, mem_range.mpr (by omega), mem_filter.mpr ⟨hx, hm⟩⟩)
  have hcover := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  rw [multiplesInInterval_card M (by decide : 0 < 11)] at hcover
  unfold finalRampCount elevenExcess
  rw [sum_range_succ', sum_sub_distrib]
  simp only [show 11 - 1 = 10 by decide, Nat.mul_div_cancel_left _ (by decide : 0 < 10),
    zero_mul, Nat.sub_zero, Nat.cast_add, ← Nat.cast_sum]
  omega

/-- When the cutoff clears every threshold by a large margin, a
competitive set must have at least ten terms of each active label. -/
theorem eleven_side_count {v M m D : ℕ} {A : Finset ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hA : A ⊆ Icc 1 M) (hm : m ≤ 10) (hD : 1 ≤ D)
    (hlo : m * v + 1000 * D ≤ M) (hhi : M + D < (m + 1) * v)
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * v [MOD 11] → j * v ≤ y + D)
    (hsize : finalRampCount 11 m M (10 * v) ≤ A.card) :
    (∀ j : ℕ, 1 ≤ j → j ≤ m → 10 ≤ (elevenClass A v j).card) ∧
    (A.card : ℤ) ≤ finalRampCount 11 m M (10 * v) +
      ∑ i ∈ range m, elevenExcess A v M (i + 1) := by
  have htotal := eleven_side_total h11 hA hhi hedge
  refine ⟨?_, htotal⟩
  let f (i : ℕ) := elevenExcess A v M (i + 1)
  have hcap (i : ℕ) (hi : i ∈ range m) : f i ≤ (D : ℤ) + 1 := by
    have hi' : i + 1 ≤ m := mem_range.mp hi
    have hle := Nat.mul_le_mul_right v hi'
    by_cases hc : 0 < (elevenClass A v (i + 1)).card
    · obtain ⟨x, a, hx, _, _, hxa, he⟩ := eleven_rank hA (by omega : (i + 1) * v ≤ M) hc
      obtain ⟨hxA, hxmod⟩ := mem_filter.mp hx
      have := hedge x hxA (i + 1) (hi'.trans hm) hxmod
      unfold f
      omega
    · unfold f elevenExcess
      omega
  intro j hj hjm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hi : i ∈ range m := mem_range.mpr hjm
  let S := (range m).erase i
  have hbound : (∑ x ∈ S, f x) ≤ 10 * ((D : ℤ) + 1) := by
    have hS : S.card ≤ 10 := card_erase_le.trans ((card_range _).le.trans hm)
    have h := sum_le_card_nsmul S f ((D : ℤ) + 1) fun x hx => hcap x (mem_of_mem_erase hx)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by omega))
  have hsum : (∑ x ∈ S, f x) + f i = ∑ x ∈ range m, f x := sum_erase_add _ _ hi
  have hs : 0 ≤ ∑ x ∈ range m, f x := by unfold f; omega
  rw [Nat.succ_eq_add_one] at hjm ⊢
  have hle := Nat.mul_le_mul_right v hjm
  have hlow : -(10 * ((D : ℤ) + 1)) ≤ f i := by omega
  unfold f elevenExcess at hlow
  omega

end Erdos361.Reciprocal
