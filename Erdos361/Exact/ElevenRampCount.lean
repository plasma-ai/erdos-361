module

public import Erdos361.Exact.ElevenRampDefs
import Erdos361.Exact.ElevenRampEdge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Accounting for the classes modulo eleven

The threshold for each label limits its size. The total size then
forces at least ten terms in each class strictly inside the cutoff.
Every missing multiple in the prefix reduces the bound by one.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem eleven_class_cap {v M j : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 M)
    (hedge : ∀ y ∈ A, ∀ i : ℕ, i ≤ 10 → y ≡ i * v [MOD 11] → i * v ≤ y + v / 1000)
    (hj : j ≤ 10) (hM : j * v ≤ M) :
    11 * (elevenClass A v j).card + j * v ≤ M + v / 1000 + 11 := by
  let C := elevenClass A v j
  let f (x : ℕ) := (M - x) / 11
  have hmaps : Set.MapsTo f C (Finset.Icc 0 ((M + v / 1000 - j * v) / 11)) := by
    intro x hx
    obtain ⟨hxA, hmod⟩ := Finset.mem_filter.mp hx
    have := hedge x hxA j hj hmod
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩
  have hinj : Set.InjOn f C := by
    intro x hx y hy heq
    obtain ⟨hxA, hxmod⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyA, hymod⟩ := Finset.mem_filter.mp hy
    have hxM := (Finset.mem_Icc.mp (hA hxA)).2
    have hyM := (Finset.mem_Icc.mp (hA hyA)).2
    have h : x % 11 = y % 11 := hxmod.trans hymod.symm
    unfold f at heq
    omega
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Nat.card_Icc] at hle
  unfold C at hle
  omega

private theorem eleven_class_total {v l : ℕ} {A : Finset ℕ}
    (hv : 1000000000000 ≤ v) (h11 : ¬ 11 ∣ 10 * v) (hl : 3 ≤ l)
    (hA : A ⊆ Finset.Icc 1 (l * v))
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * v [MOD 11] → j * v ≤ y + v / 1000) :
    A.card + (multiplesInInterval (3 * v - 1) 11 \ A).card ≤
      l * v / 11 + ∑ i ∈ Finset.range l, (elevenClass A v (i + 1)).card := by
  let P := multiplesInInterval (l * v) 11
  let F := fun i => elevenClass A v (i + 1)
  have hsub : A ⊆ (P ∩ A) ∪ (Finset.range l).biUnion F := by
    intro x hx
    obtain ⟨hx1, hxl⟩ := Finset.mem_Icc.mp (hA hx)
    obtain ⟨j, hj, hm⟩ := eleven_label h11 x
    have hjl : j ≤ l := by
      by_contra! h
      have hle := Nat.mul_le_mul_right v (show l + 1 ≤ j from h)
      rw [Nat.succ_mul] at hle
      have := hedge x hx j hj hm
      omega
    cases j with
    | zero =>
      rw [Nat.zero_mul] at hm
      have hd := Nat.modEq_zero_iff_dvd.mp hm
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
        ⟨x / 11, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mul_div_cancel' hd⟩, hx⟩)
    | succ j =>
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hx, hm⟩⟩)
  have hh : (multiplesInInterval (3 * v - 1) 11 \ A).card ≤ (P \ A).card := by
    apply Finset.card_le_card
    apply Finset.sdiff_subset_sdiff _ (Finset.Subset.refl _)
    exact Finset.image_mono _ (Finset.Icc_subset_Icc_right
      (Nat.div_le_div_right ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hl))))
  have hsplit := Finset.card_sdiff_add_card_inter P A
  have hcount : P.card = l * v / 11 := multiplesInInterval_card _ (by decide)
  have hcover := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _)
  unfold F at hcover
  omega

/-- At three tenths the first two nonzero classes are active. -/
theorem eleven_count_three {v : ℕ} {A : Finset ℕ}
    (hv : 1000000000000 ≤ v) (h11 : ¬ 11 ∣ 10 * v)
    (hA : A ⊆ Finset.Icc 1 (3 * v))
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * v [MOD 11] → j * v ≤ y + v / 1000)
    (hsize : 6 * v / 11 ≤ A.card + 10) :
    let e := elevenExcess A v (3 * v)
    let H := (multiplesInInterval (3 * v - 1) 11 \ A).card
    (∀ j : ℕ, 1 ≤ j → j < 3 → 10 ≤ (elevenClass A v j).card) ∧
      (A.card : ℤ) ≤ ((v / 11 + 2 * v / 11 + 3 * v / 11 : ℕ) : ℤ) +
        e 1 + e 2 + e 3 - H := by
  have htotal := eleven_class_total hv h11 (by decide : 3 ≤ 3) hA hedge
  norm_num [Finset.sum_range_succ] at htotal
  refine ⟨?_, ?_⟩
  · have hc (i : ℕ) (hi : i ≤ 3) :=
      eleven_class_cap hA hedge (show i ≤ 10 by omega) (Nat.mul_le_mul_right v hi)
    have h1 := hc 1 (by decide)
    have h2 := hc 2 (by decide)
    have h3 := hc 3 (by decide)
    intro j hj hl
    interval_cases j <;> omega
  · simp only [elevenExcess, ← Nat.sub_mul]
    norm_num only [Nat.reduceSub, one_mul, zero_mul]
    omega

/-- At seven tenths all six interior classes are active. -/
theorem eleven_count_seven {v : ℕ} {A : Finset ℕ}
    (hv : 1000000000000 ≤ v) (h11 : ¬ 11 ∣ 10 * v)
    (hA : A ⊆ Finset.Icc 1 (7 * v))
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * v [MOD 11] → j * v ≤ y + v / 1000)
    (hsize : 28 * v / 11 ≤ A.card + 10) :
    let e := elevenExcess A v (7 * v)
    let H := (multiplesInInterval (3 * v - 1) 11 \ A).card
    (∀ j : ℕ, 1 ≤ j → j < 7 → 10 ≤ (elevenClass A v j).card) ∧
      (A.card : ℤ) ≤ ((v / 11 + 2 * v / 11 + 3 * v / 11 + 4 * v / 11 +
        5 * v / 11 + 6 * v / 11 + 7 * v / 11 : ℕ) : ℤ) +
        e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 - H := by
  have htotal := eleven_class_total hv h11 (by decide : 3 ≤ 7) hA hedge
  norm_num [Finset.sum_range_succ] at htotal
  refine ⟨?_, ?_⟩
  · have hc (i : ℕ) (hi : i ≤ 7) :=
      eleven_class_cap hA hedge (show i ≤ 10 by omega) (Nat.mul_le_mul_right v hi)
    have h1 := hc 1 (by decide)
    have h2 := hc 2 (by decide)
    have h3 := hc 3 (by decide)
    have h4 := hc 4 (by decide)
    have h5 := hc 5 (by decide)
    have h6 := hc 6 (by decide)
    have h7 := hc 7 (by decide)
    intro j hj hl
    interval_cases j <;> omega
  · simp only [elevenExcess, ← Nat.sub_mul]
    norm_num only [Nat.reduceSub, one_mul, zero_mul]
    omega

end Erdos361.Reciprocal
