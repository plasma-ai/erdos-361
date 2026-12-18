module

public import Erdos361.Exact.SevenMoreNearRank
import Erdos361.Exact.SevenLabels

/-!
# Locating six terms of label one

A pair of nonmultiples cannot have total label six. This leaves at
most one substantial class from each pair {1,5} and {2,4}. The mixed
costs rule out label four, and the cost of label two then forces
six terms of label one near the first threshold.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem seven_more_near_total {C : Finset ℕ} {n : ℕ}
    (h7 : ¬ 7 ∣ n) (hdiv : ∀ x ∈ C, ¬ 7 ∣ x) :
    C.card ≤ (sevenMoreClass C n 1).card + (sevenMoreClass C n 2).card +
      (sevenMoreClass C n 3).card + (sevenMoreClass C n 4).card +
      (sevenMoreClass C n 5).card + (sevenMoreClass C n 6).card := by
  let X := sevenMoreClass C n
  have hcover : C ⊆ X 1 ∪ (X 2 ∪ (X 3 ∪ (X 4 ∪ (X 5 ∪ X 6)))) := by
    intro x hx
    simp only [X, sevenMoreClass, mem_union, mem_filter, hx, true_and]
    exact seven_label h7 (hdiv x hx)
  have := card_le_card hcover
  have := card_union_le (X 1) (X 2 ∪ (X 3 ∪ (X 4 ∪ (X 5 ∪ X 6))))
  have := card_union_le (X 2) (X 3 ∪ (X 4 ∪ (X 5 ∪ X 6)))
  have := card_union_le (X 3) (X 4 ∪ (X 5 ∪ X 6))
  have := card_union_le (X 4) (X 5 ∪ X 6)
  have := card_union_le (X 5) (X 6)
  change C.card ≤ (X 1).card + (X 2).card + (X 3).card + (X 4).card +
    (X 5).card + (X 6).card
  omega

private theorem seven_more_near_count {C : Finset ℕ} {N n : ℕ} (h7 : ¬ 7 ∣ n)
    (hl : 7 * n ≤ 20 * N) (hu : 100 * (N + 1) ≤ 49 * n) (hn : 100000000 ≤ n)
    (hC : C ⊆ Icc 1 N) (hdiv : ∀ x ∈ C, ¬ 7 ∣ x)
    (hsize : (N - n / 6) / 7 + (N - n / 3) / 7 ≤ C.card)
    (hhit : ∀ B ⊆ C, 7 ∣ (∑ b ∈ B, b) + 6 * n → 9999 * n < 10000 * (∑ b ∈ B, b)) :
    6 ≤ (sevenMoreClass C n 1).card ∧
      sevenMoreLimit N (sevenMoreClass C n 1) ≤ n / 6 + n / 10000 := by
  let c (j : ℕ) := (sevenMoreClass C n j).card
  have hsingle (j m : ℕ) (hm : m ≤ 6) (hmod : 7 ∣ m * j + 1) (hc : m ≤ c j) :
      9999 * n < 10000 * (m * (N + 42 - 7 * c j)) :=
    seven_more_near_single hC hhit hm hmod hc
  have hmixed (j k m : ℕ) (hm : m ≤ 6) (hmod : 7 ∣ m * j + k + 1)
      (hsep : ∀ x : ℕ, 7 ∣ x + j * n → ¬ 7 ∣ x + k * n)
      (hc : m ≤ c j) (hk : 1 ≤ c k) :
      9999 * n < 10000 * (m * (N + 42 - 7 * c j) + (N + 42 - 7 * c k)) :=
    seven_more_near_mixed hC hhit hm hmod hsep hc hk
  have h₃ : c 3 ≤ 1 := by
    by_contra! h
    have := hsingle 3 2 (by decide) (by decide) h
    omega
  have h₆ : c 6 = 0 := by
    by_contra! h
    have := hsingle 6 1 (by decide) (by decide) (by omega)
    omega
  have h₁₅ : c 1 = 0 ∨ c 5 = 0 := by
    by_contra! h
    have := hmixed 1 5 1 (by decide) (by decide) (by intro x; omega) (by omega) (by omega)
    omega
  have h₂₄ : c 2 = 0 ∨ c 4 = 0 := by
    by_contra! h
    have := hmixed 2 4 1 (by decide) (by decide) (by intro x; omega) (by omega) (by omega)
    omega
  have hcount : 2 * N ≤ 7 * (c 1 + c 2 + c 4 + c 5) + n / 2 + 21 := by
    have htotal : C.card ≤ c 1 + c 2 + c 3 + c 4 + c 5 + c 6 :=
      seven_more_near_total h7 hdiv
    omega
  have h₁ : 420000 * c 1 + 9999 * n ≤ 60000 * (N + 42) := by
    by_cases h : 6 ≤ c 1
    · have := hsingle 1 6 (by decide) (by decide) h
      omega
    · omega
  have h₂ : 210000 * c 2 + 9999 * n ≤ 30000 * (N + 42) := by
    by_cases h : 3 ≤ c 2
    · have := hsingle 2 3 (by decide) (by decide) h
      omega
    · omega
  have h₄ : 350000 * c 4 + 9999 * n ≤ 50000 * (N + 42) := by
    by_cases h : 5 ≤ c 4
    · have := hsingle 4 5 (by decide) (by decide) h
      omega
    · omega
  have h₅ : 280000 * c 5 + 9999 * n ≤ 40000 * (N + 42) := by
    by_cases h : 4 ≤ c 5
    · have := hsingle 5 4 (by decide) (by decide) h
      omega
    · omega
  have hfour : c 4 = 0 := by
    by_contra! h
    have htwo := h₂₄.resolve_right h
    rcases h₁₅ with hzero | hzero
    · have := hmixed 4 5 2 (by decide) (by decide) (by intro x; omega) (by omega) (by omega)
      omega
    · have := hmixed 1 4 2 (by decide) (by decide) (by intro x; omega) (by omega) (by omega)
      omega
  have hfive : c 5 = 0 := by omega
  change 6 ≤ c 1 ∧ N + 42 - 7 * c 1 ≤ n / 6 + n / 10000
  omega

/-- A competitive prefix with few missing multiples has six terms
of label one below the first threshold plus n/10000. -/
theorem seven_more_near {A : Finset ℕ} {N n : ℕ} (h6 : 6 ∣ n) (h7 : ¬ 7 ∣ n)
    (hl : 7 * n ≤ 20 * N) (hu : 100 * (N + 1) ≤ 49 * n) (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hsize : sevenMoreCount N n ≤ A.card)
    (hholes : 1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n) :
    6 ≤ ((A.filter fun x => 7 ∣ x + n).filter (· ≤ n / 6 + n / 10000)).card := by
  let C := A \ multiplesInInterval N 7
  have hC : C ⊆ Icc 1 N := sdiff_subset.trans hA
  have hdiv (x : ℕ) (hx : x ∈ C) : ¬ 7 ∣ x := by
    intro h
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp (hC hx)
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨x / 7, mem_Icc.mpr
      ⟨by omega, by omega⟩, Nat.mul_div_cancel' h⟩)
  have hcount : (N - n / 6) / 7 + (N - n / 3) / 7 ≤ C.card := by
    have h : A.card ≤ C.card + (multiplesInInterval N 7).card := card_le_card_sdiff_add_card
    rw [multiplesInInterval_card N (by decide)] at h
    unfold sevenMoreCount at hsize
    omega
  have hhit (B : Finset ℕ) (hB : B ⊆ C) (hd : 7 ∣ (∑ b ∈ B, b) + 6 * n) :
      9999 * n < 10000 * (∑ b ∈ B, b) := by
    by_contra! h
    apply forbid_deficit_of_multiples (k := 3) (by decide) ha hB <;> omega
  obtain ⟨hc, hu'⟩ := seven_more_near_count h7 hl hu (by omega) hC hdiv hcount hhit
  apply (seven_more_near_rank hC (by decide) hc).trans
  apply card_le_card
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := mem_filter.mp hx
  obtain ⟨hxC, hxd⟩ := mem_filter.mp hx₁
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hxC).1, by simpa using hxd⟩,
    hx₂.trans hu'⟩

end Erdos361.Reciprocal
