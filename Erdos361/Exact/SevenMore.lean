module

public import Erdos361.Reciprocal.Lower
import Erdos361.Exact.SevenLabels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Choose

/-!
# Order-seven witnesses between one third and one half

At both cutoffs include the two extra sites n / 6 and n / 6 - 7.
With labels at most three, the strict progressions have enough
slack to pay for these two sites in every representation of n.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The three strict progressions through the lower cutoff. -/
def sevenMoreCount (N n : ℕ) : ℕ :=
  N / 7 + (N - n / 6) / 7 + (N - n / 3) / 7

/-- A strict term of label j has 3x ≥ j(n/2 + 7). The two
extra terms of label one need allowances of 28 and 7. -/
private def SevenMoreSite (n x : ℕ) : Prop :=
  ∃ j : ℕ, 7 ∣ x + j * n ∧ j * (n / 2 + 7) ≤ 3 * x +
    (if x = n / 6 - 7 then 28 else 0) + (if x = n / 6 then 7 else 0)

/-- The total label must be at least six. The resulting excess
of 42 exceeds the two allowances together. -/
private theorem seven_more_avoids {n : ℕ} {A : Finset ℕ} (h6 : 6 ∣ n) (h7 : ¬ 7 ∣ n)
    (hA : ∀ x ∈ A, SevenMoreSite n x) : Avoids A n := by
  intro B hB hsum
  choose! j hj hle using fun x (hx : x ∈ B) => hA x (Finset.mem_powerset.mp hB hx)
  have hd : 7 ∣ ∑ x ∈ B, (x + j x * n) := Finset.dvd_sum hj
  rw [Finset.sum_add_distrib, hsum, ← Finset.sum_mul, Nat.add_comm, ← Nat.succ_mul] at hd
  have := ((by decide : Nat.Prime 7).dvd_mul.mp hd).resolve_right h7
  have hmin := Nat.mul_le_mul_right (n / 2 + 7) (show 6 ≤ ∑ x ∈ B, j x by omega)
  have h := Finset.sum_le_sum hle
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hsum, Finset.sum_ite_eq', Finset.sum_ite_eq'] at h
  split_ifs at h <;> omega

/-- Each pair strictly between the prefix and midpoint contains
a strict site of label at most three. -/
private theorem seven_more_pair {n y : ℕ} (h6 : 6 ∣ n) (h7 : ¬ 7 ∣ n)
    (hl : n / 3 < y) (hu : 2 * y < n) :
    SevenMoreSite n y ∨ SevenMoreSite n (n - y) := by
  by_cases h : 7 ∣ y
  · exact Or.inl ⟨0, by omega, by omega⟩
  rcases seven_label h7 h with h₁ | h₂ | h₃ | h₄ | h₅ | h₆
  · exact Or.inl ⟨1, h₁, by omega⟩
  · exact Or.inl ⟨2, h₂, by omega⟩
  · exact Or.inr ⟨3, by omega, by omega⟩
  · exact Or.inr ⟨2, by omega, by omega⟩
  · exact Or.inr ⟨1, by omega, by omega⟩
  · exact Or.inr ⟨0, by omega, by omega⟩

/-- The label-one progression starts at n / 6 - 7. The other
two progressions start strictly above their thresholds. -/
private theorem seven_more_prefix {n N : ℕ} (h6 : 6 ∣ n) (h7 : ¬ 7 ∣ n)
    (hn : 60 ≤ n) (hlo : n / 3 ≤ N) :
    ∃ A ⊆ Finset.Icc 1 N, A.card = sevenMoreCount N n + 2 ∧
      ∀ x ∈ A, SevenMoreSite n x := by
  let M := multiplesInInterval N 7
  let P := (Finset.range ((N - n / 6) / 7 + 2)).image fun i => n / 6 - 7 + 7 * i
  let Q := (Finset.range ((N - n / 3) / 7)).image fun i => n / 3 + 7 + 7 * i
  have hm (x : ℕ) (hx : x ∈ M) : 7 ∣ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact dvd_mul_right 7 i
  have hp (x : ℕ) (hx : x ∈ P) : x ∈ Finset.Icc 1 N ∧ 7 ∣ x + n ∧ SevenMoreSite n x := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, 1, by omega,
      by split_ifs <;> omega⟩
  have hq (x : ℕ) (hx : x ∈ Q) : x ∈ Finset.Icc 1 N ∧ 7 ∣ x + 2 * n ∧ SevenMoreSite n x := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, 2, by omega, by omega⟩
  have hd : Disjoint M P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have := hm x hx
    have := (hp x hy).2.1
    omega
  have hd' : Disjoint (M ∪ P) Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have := (hq x hy).2.1
    rcases Finset.mem_union.mp hx with h | h
    · have := hm x h
      omega
    · have := (hp x h).2.1
      omega
  refine ⟨M ∪ P ∪ Q, Finset.union_subset (Finset.union_subset
    (multiplesInInterval_subset N (by decide)) (fun _ hx => (hp _ hx).1))
    (fun _ hx => (hq _ hx).1), ?_, ?_⟩
  · have hinj (t : ℕ) : Function.Injective (fun i : ℕ => t + 7 * i) := by
      intro i j h
      dsimp at h
      omega
    rw [Finset.card_union_of_disjoint hd', Finset.card_union_of_disjoint hd,
      show M.card = N / 7 from multiplesInInterval_card N (by decide),
      Finset.card_image_of_injective _ (hinj _), Finset.card_range,
      Finset.card_image_of_injective _ (hinj _), Finset.card_range]
    unfold sevenMoreCount
    omega
  · intro x hx
    simp only [Finset.mem_union] at hx
    rcases hx with (h | h) | h
    · exact ⟨0, by simpa using hm x h, by omega⟩
    · exact (hp x h).2.2
    · exact (hq x h).2.2

/-- Extend the prefix by one term per complementary pair, leaving
only the midpoint empty. -/
theorem seven_more_lower {n N : ℕ} (h6 : 6 ∣ n) (h7 : ¬ 7 ∣ n)
    (hn : 60 ≤ n) (hlo : n / 3 ≤ N) (hhi : 2 * N < n) :
    sevenMoreCount N n + 2 ≤ intervalMaximumSize N n ∧
      n / 2 - N + sevenMoreCount N n + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  classical
  obtain ⟨A, hA, hcard, hs⟩ := seven_more_prefix h6 h7 hn hlo
  constructor
  · rw [← hcard]
    exact le_intervalMaximumSize hA (seven_more_avoids h6 h7 hs)
  let Y := Finset.Ioo N (n / 2)
  let pick (y : ℕ) := if SevenMoreSite n y then y else n - y
  have hpick (y : ℕ) (hy : y ∈ Y) : N < pick y ∧ pick y ≤ n - N - 1 ∧
      min (pick y) (n - pick y) = y ∧ SevenMoreSite n (pick y) := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hy
    have h := seven_more_pair (y := y) h6 h7 (by omega) (by omega)
    unfold pick
    split
    · rename_i hy
      exact ⟨by omega, by omega, by omega, hy⟩
    · rename_i hy
      exact ⟨by omega, by omega, by omega, h.resolve_left hy⟩
  have hinj : Set.InjOn pick Y := by
    intro x hx y hy he
    rw [← (hpick x hx).2.2.1, ← (hpick y hy).2.2.1, he]
  have hd : Disjoint (Y.image pick) A := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick y hyY).1.not_ge (Finset.mem_Icc.mp (hA hy)).2
  have hsize : (Y.image pick ∪ A).card = n / 2 - N + sevenMoreCount N n + 1 := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hinj, Nat.card_Ioo, hcard]
    omega
  have hsub : Y.image pick ∪ A ⊆ Finset.Icc 1 (n - N - 1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hl, hu, _⟩ := hpick y hy
      exact Finset.mem_Icc.mpr ⟨by omega, hu⟩
    · obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hA h)
      exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
  rw [← hsize]
  apply le_intervalMaximumSize hsub
  apply seven_more_avoids h6 h7
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    exact (hpick y hy).2.2.2
  · exact hs x h

end Erdos361.Reciprocal
