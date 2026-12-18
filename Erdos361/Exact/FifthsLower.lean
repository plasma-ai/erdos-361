module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr

/-!
# The two bands at two fifths

Write n = 30t. The two bands have labels one and two. The lower
construction adds 1 and 2 with label zero. The reflected construction
adds the interval starting at 15t with label three.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private def fifthsBands (t e a b M : ℕ) : Finset ℕ :=
  Icc 1 e ∪ Icc (5 * t) (6 * t) ∪ Icc a b ∪ Icc (15 * t) M

/-- The lower endpoints force the total label to be at most five.
The upper endpoints then fall short of the target, since each
exceptional position contributes at most once. -/
private theorem fifths_avoids {t k V d a b p q : ℕ} {A : Finset ℕ}
    (hV : 0 < V) (hk : k * (30 * t) = 5 * V) (hp : p + q ≤ 3)
    (hlabel : ∀ x ∈ A, ∃ j : ℕ,
      j * (15 * t + 1) ≤ 3 * x + (if x = 5 * t then 1 else 0) + (if x = d then 3 else 0) ∧
      k * x ≤ j * (V - 1) + (if x = 6 * t then 1 else 0) +
        (if x = a then p else 0) + (if x = b then q else 0)) :
    Avoids A (30 * t) := by
  intro B hB hs
  choose! j hj using fun x (hx : x ∈ B) => hlabel x (mem_powerset.mp hB hx)
  have h₅ : ∑ x ∈ B, j x ≤ 5 := by
    have h := sum_le_sum (fun x hx => (hj x hx).1)
    simp only [sum_add_distrib, ← sum_mul, ← mul_sum B (fun x => x) 3, sum_ite_eq', hs] at h
    have h' : (∑ x ∈ B, j x) * (15 * t + 1) ≤ 3 * (30 * t) + 1 + 3 := by
      apply h.trans
      gcongr <;> split <;> omega
    by_contra! hh
    have := Nat.mul_le_mul_right (15 * t + 1) hh
    omega
  have h := sum_le_sum (fun x hx => (hj x hx).2)
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum B (fun x => x) k, sum_ite_eq', hs, hk] at h
  have h' : 5 * V ≤ 5 * (V - 1) + 1 + p + q := by
    apply h.trans
    gcongr <;> split <;> omega
  omega

/-- The four pieces are disjoint, allowing either outer piece to be empty. -/
private theorem fifths_count {t e a b M N : ℕ} (he : e < 5 * t) (ha : 6 * t < a)
    (hb : b < 15 * t) (h₁ : 6 * t ≤ N) (h₂ : b ≤ N) (h₃ : M ≤ N)
    (hA : Avoids (fifthsBands t e a b M) (30 * t)) :
    e + (t + 1) + (b + 1 - a) + (M + 1 - 15 * t) ≤ intervalMaximumSize N (30 * t) := by
  have hsub : fifthsBands t e a b M ⊆ Icc 1 N := by
    intro x hx
    simp only [fifthsBands, mem_union, mem_Icc] at hx ⊢
    omega
  have h₄ : Disjoint (Icc 1 e) (Icc (5 * t) (6 * t)) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [mem_Icc] at hx hy
    omega
  have h₅ : Disjoint (Icc 1 e ∪ Icc (5 * t) (6 * t)) (Icc a b) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [mem_union, mem_Icc] at hx hy
    omega
  have h₆ : Disjoint (Icc 1 e ∪ Icc (5 * t) (6 * t) ∪ Icc a b) (Icc (15 * t) M) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [mem_union, mem_Icc] at hx hy
    omega
  have h := le_intervalMaximumSize hsub hA
  rw [fifthsBands, card_union_of_disjoint h₆, card_union_of_disjoint h₅,
    card_union_of_disjoint h₄] at h
  simp only [Nat.card_Icc] at h
  omega

/-- Shorten the second band by two sites to allow both low terms. -/
private theorem fifths_base {t N : ℕ} (ht : 2 ≤ t) (hN : 12 * t - 2 ≤ N) :
    3 * t + 2 ≤ intervalMaximumSize N (30 * t) := by
  have hA : Avoids (fifthsBands t 2 (10 * t) (12 * t - 2) 0) (30 * t) := by
    apply fifths_avoids (k := 1) (V := 6 * t) (d := 10 * t) (a := 1) (b := 2)
      (p := 1) (q := 2) (by omega) (by omega) (by decide)
    intro x hx
    simp only [fifthsBands, mem_union, mem_Icc] at hx
    rcases hx with ((h | h) | h) | h
    · exact ⟨0, by split_ifs <;> omega⟩
    · exact ⟨1, by split_ifs <;> omega⟩
    · exact ⟨2, by split_ifs <;> omega⟩
    · omega
  have := fifths_count (N := N) (by omega) (by omega) (by omega)
    (by omega) hN (by omega) hA
  omega

/-- At 3n/5 we exchange the last site of the second band for the
last site of the reflected interval. -/
private theorem fifths_reflected {t M z : ℕ} (ht : 2 ≤ t) (hz : z ≤ 1)
    (hlo : 15 * t ≤ M) (hhi : M < 18 * t + z) :
    3 * t + 1 - z + (M + 1 - 15 * t) ≤ intervalMaximumSize M (30 * t) := by
  have hA : Avoids (fifthsBands t 0 (10 * t + 1) (12 * t - z) M) (30 * t) := by
    apply fifths_avoids (k := 3) (V := 18 * t) (d := 15 * t) (a := 12 * t) (b := 18 * t)
      (p := 2 * (1 - z)) (q := 3 * z) (by omega) (by omega) (by omega)
    intro x hx
    simp only [fifthsBands, mem_union, mem_Icc] at hx
    rcases hx with ((h | h) | h) | h
    · omega
    · exact ⟨1, by split_ifs <;> omega⟩
    · exact ⟨2, by split_ifs <;> omega⟩
    · exact ⟨3, by split_ifs <;> omega⟩
  have := fifths_count (N := M) (by omega) (by omega) (by omega)
    (by omega) (by omega) le_rfl hA
  omega

/-- The two literal floor cutoffs on multiples of thirty. -/
theorem fifths_lower {n : ℕ} (hd : 30 ∣ n) (hn : 1000 ≤ n) :
    n / 10 + 2 ≤ intervalMaximumSize (2 * n / 5) n ∧
      n / 5 + 1 ≤ intervalMaximumSize (3 * n / 5) n := by
  obtain ⟨t, rfl⟩ := hd
  constructor
  · have := fifths_base (t := t) (N := 2 * (30 * t) / 5) (by omega) (by omega)
    omega
  · have := fifths_reflected (t := t) (M := 3 * (30 * t) / 5) (z := 1)
      (by omega) le_rfl (by omega) (by omega)
    omega

/-- Beyond two fifths the lower count is constant and each additional
site in the strict prefix removes one from the reflected count. -/
theorem fifths_lower_right {n N : ℕ} (hd : 30 ∣ n) (hn : 1000 ≤ n)
    (hl : 2 * n / 5 ≤ N) (hu : N < n / 2) :
    n / 10 + 2 ≤ intervalMaximumSize N n ∧
      n / 2 - N + n / 10 + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  obtain ⟨t, rfl⟩ := hd
  constructor
  · have := fifths_base (t := t) (N := N) (by omega) (by omega)
    omega
  · have := fifths_reflected (t := t) (M := 30 * t - N - 1) (z := 0)
      (by omega) (by decide) (by omega) (by omega)
    omega

end Erdos361.Reciprocal
