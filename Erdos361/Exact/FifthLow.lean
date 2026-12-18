module

public import Erdos361.Exact.FifthLowEleven
import Erdos361.Exact.FifthLowProgression
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic

/-!
# The lower construction modulo thirteen on the fifth band

Take all multiples of thirteen. Start the first nonzero progression
three steps below n / 12 and the second one step above n / 6.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A representation requires total label at least twelve. Each unit
of label contributes n / 12 + 26 before deducting the possible deficits
of the five low sites of label one and three low sites of label two. -/
private theorem fifth_thirteen_avoids {n : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hp : ¬ 13 ∣ n) (hn : 100000000 ≤ n)
    (hA : ∀ x ∈ A, 13 ∣ x ∨
      (13 ∣ x + n ∧ ∃ i : ℕ, x = n / 12 - 39 + 13 * i) ∨
      (13 ∣ x + 2 * n ∧ ∃ i : ℕ, x = 2 * (n / 12) + 13 + 13 * i)) :
    Avoids A n := by
  intro B hB hsum
  have hBA := Finset.mem_powerset.mp hB
  let T := B.filter (fun x => 13 ∣ x + n)
  let V := B.filter (fun x => 13 ∣ x + 2 * n)
  have hdiv : 13 ∣ ∑ x ∈ B, (x + (if 13 ∣ x + n then n else 0) +
      (if 13 ∣ x + 2 * n then 2 * n else 0)) := by
    apply Finset.dvd_sum
    intro x hx
    have := hA x (hBA hx)
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    ← Nat.mul_assoc] at hdiv
  have hcard : 12 ≤ T.card + 2 * V.card := by
    have h : 13 ∣ (T.card + 2 * V.card + 1) * n := by
      rw [Nat.succ_mul, Nat.add_mul, Nat.mul_comm 2 V.card]
      change 13 ∣ n + T.card * n + V.card * 2 * n at hdiv
      omega
    have := ((by decide : Nat.Prime 13).dvd_mul.mp h).resolve_right hp
    omega
  have ht (x : ℕ) (hx : x ∈ T) : ∃ i : ℕ, x = n / 12 - 39 + 13 * i := by
    obtain ⟨hxB, hx1⟩ := Finset.mem_filter.mp hx
    rcases hA x (hBA hxB) with h | h | h
    · omega
    · exact h.2
    · omega
  have hv (x : ℕ) (hx : x ∈ V) : ∃ i : ℕ, x = 2 * (n / 12) + 13 + 13 * i := by
    obtain ⟨hxB, hx2⟩ := Finset.mem_filter.mp hx
    rcases hA x (hBA hxB) with h | h | h
    · omega
    · omega
    · exact h.2
  have hdis : Disjoint T V := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx1 := (Finset.mem_filter.mp hx).2
    have hx2 := (Finset.mem_filter.mp hy).2
    omega
  have hsub : T ∪ V ⊆ B := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle := (Finset.sum_le_sum_of_subset (f := fun x => x) hsub).trans_eq hsum
  rw [Finset.sum_union hdis] at hle
  have h1 := fifth_low_progression ht 5
  have h2 := fifth_low_progression hv 3
  have h3 := Nat.mul_le_mul_right (n / 12 + 26) hcard
  rw [show n / 12 - 39 + 13 * 5 = n / 12 + 26 by omega] at h1
  rw [show 2 * (n / 12) + 13 + 13 * 3 = 2 * (n / 12 + 26) by omega,
    ← Nat.mul_assoc] at h2
  rw [Nat.add_mul, Nat.mul_comm 2 V.card] at h3
  omega

/-- The two nonzero progressions add four sites to the strict count. -/
theorem fifth_thirteen_lower {n N : ℕ} (hd : 420 ∣ n) (hp : ¬ 13 ∣ n)
    (hn : 100000000 ≤ n) (hl : n / 6 + 1000 ≤ N) (_hu : 5 * N + 1000 ≤ n) :
    N / 13 + (N - n / 12) / 13 + (N - 2 * (n / 12)) / 13 + 4 ≤ intervalMaximumSize N n := by
  let M := multiplesInInterval N 13
  let T := (Finset.range ((N - n / 12) / 13 + 4)).image fun i => n / 12 - 39 + 13 * i
  let V := (Finset.range ((N - 2 * (n / 12)) / 13)).image fun i => 2 * (n / 12) + 13 + 13 * i
  have hm (x : ℕ) (hx : x ∈ M) : 13 ∣ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact dvd_mul_right 13 i
  have ht (x : ℕ) (hx : x ∈ T) : x ∈ Finset.Icc 1 N ∧ 13 ∣ x + n ∧
      ∃ i : ℕ, x = n / 12 - 39 + 13 * i := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, i, rfl⟩
  have hv (x : ℕ) (hx : x ∈ V) : x ∈ Finset.Icc 1 N ∧ 13 ∣ x + 2 * n ∧
      ∃ i : ℕ, x = 2 * (n / 12) + 13 + 13 * i := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, i, rfl⟩
  have hdis : Disjoint M T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have := hm x hx
    have := (ht x hy).2.1
    omega
  have hdis' : Disjoint (M ∪ T) V := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have := (hv x hy).2.1
    rcases Finset.mem_union.mp hx with h | h
    · have := hm x h
      omega
    · have := (ht x h).2.1
      omega
  have hsize : (M ∪ T ∪ V).card =
      N / 13 + (N - n / 12) / 13 + (N - 2 * (n / 12)) / 13 + 4 := by
    have hinj (a : ℕ) : Function.Injective (fun i : ℕ => a + 13 * i) := by
      intro i j h
      dsimp at h
      omega
    rw [Finset.card_union_of_disjoint hdis', Finset.card_union_of_disjoint hdis,
      show M.card = N / 13 from multiplesInInterval_card N (by decide),
      Finset.card_image_of_injective _ (hinj _), Finset.card_image_of_injective _ (hinj _),
      Finset.card_range, Finset.card_range]
    omega
  rw [← hsize]
  apply le_intervalMaximumSize (Finset.union_subset (Finset.union_subset
    (multiplesInInterval_subset N (by decide)) (fun _ hx => (ht _ hx).1)) (fun _ hx => (hv _ hx).1))
  apply fifth_thirteen_avoids hd hp hn
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact Or.inl (hm x h)
    · exact Or.inr (Or.inl (ht x h).2)
  · exact Or.inr (Or.inr (hv x h).2)

end Erdos361.Reciprocal
