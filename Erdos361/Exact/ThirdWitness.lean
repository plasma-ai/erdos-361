module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# An interval construction above two thirds

Start the prefix at the ceiling of n / 4 and stop at N. The upper interval
starts at n / 2. Each prefix sum of at least two terms exceeds the midpoint.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Among two or more distinct terms, at least one exceeds the lower endpoint. -/
private theorem third_lower_sum {B : Finset ℕ} {u : ℕ} (hB : ∀ x ∈ B, u ≤ x)
    (hcard : 1 < B.card) : B.card * u < ∑ x ∈ B, x := by
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hcard
  have hlt : ∃ z ∈ B, u < z := by
    by_cases h : u < x
    · exact ⟨x, hx, h⟩
    · have := hB x hx
      have := hB y hy
      exact ⟨y, hy, by omega⟩
  simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_lt_sum hB hlt

/-- A sum using a high term has no available complement. A sum of prefix
terms falls short with at most three terms and overshoots with four. -/
theorem third_witness {n M N : ℕ} (hn : 6 ∣ n) (hN : N = n - M - 1) (hM : M < n)
    (hl : n / 4 < N) (hr : 3 * N ≤ n) : n / 4 + 1 ≤ intervalMaximumSize M n := by
  let A := Finset.Icc ((n + 3) / 4) N ∪ Finset.Icc (n / 2) M
  have hd : Disjoint (Finset.Icc ((n + 3) / 4) N) (Finset.Icc (n / 2) M) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have := (Finset.mem_Icc.mp hx).2
    have := (Finset.mem_Icc.mp hy).1
    omega
  have hcard : A.card = n / 4 + 1 := by
    rw [Finset.card_union_of_disjoint hd, Nat.card_Icc, Nat.card_Icc]
    omega
  have hmem (x : ℕ) (hx : x ∈ A) : (n + 3) / 4 ≤ x ∧ x ≤ M ∧ (x ≤ N ∨ n / 2 ≤ x) := by
    simp only [A, Finset.mem_union, Finset.mem_Icc] at hx
    omega
  have hsub : A ⊆ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨hlo, hhi, _⟩ := hmem x hx
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  rw [← hcard]
  apply le_intervalMaximumSize hsub
  intro B hB hsum
  have hb (x : ℕ) (hx : x ∈ B) := hmem x (Finset.mem_powerset.mp hB hx)
  by_cases hu : ∃ x ∈ B, n / 2 ≤ x
  · obtain ⟨x, hx, hhigh⟩ := hu
    have hrest : (∑ y ∈ B.erase x, y) + x = n :=
      (Finset.sum_erase_add _ (fun y => y) hx).trans hsum
    have hxM := (hb x hx).2.1
    by_cases hmany : 1 < (B.erase x).card
    · have hgt := third_lower_sum (u := (n + 3) / 4) (B := B.erase x)
        (fun y hy => (hb y (Finset.mem_of_mem_erase hy)).1) hmany
      have := Nat.mul_le_mul_right ((n + 3) / 4) (show 2 ≤ (B.erase x).card by omega)
      omega
    by_cases hempty : (B.erase x).card = 0
    · rw [Finset.card_eq_zero.mp hempty, Finset.sum_empty] at hrest
      omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (B.erase x).card = 1 by omega)
    have hye : y ∈ B.erase x := by simp [hy]
    obtain ⟨hne, hyB⟩ := Finset.mem_erase.mp hye
    have := hb y hyB
    rw [hy, Finset.sum_singleton] at hrest
    omega
  push Not at hu
  have htop (x : ℕ) (hx : x ∈ B) : x ≤ N := (hb x hx).2.2.resolve_right (hu x hx).not_ge
  by_cases hsmall : B.card ≤ 1
  · have hle := Finset.sum_le_sum htop
    rw [Finset.sum_const, smul_eq_mul] at hle
    have := Nat.mul_le_mul_right N hsmall
    omega
  have htwo : 1 < B.card := by omega
  by_cases hlarge : 4 ≤ B.card
  · have hgt := third_lower_sum (fun x hx => (hb x hx).1) htwo
    have := Nat.mul_le_mul_right ((n + 3) / 4) hlarge
    omega
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp htwo
  have hlt : ∃ z ∈ B, z < N := by
    by_cases h : x < N
    · exact ⟨x, hx, h⟩
    · have := htop x hx
      have := htop y hy
      exact ⟨y, hy, by omega⟩
  have hmax := Finset.sum_lt_sum htop hlt
  rw [Finset.sum_const, smul_eq_mul] at hmax
  have := Nat.mul_le_mul_right N (show B.card ≤ 3 by omega)
  omega

end Erdos361.Reciprocal
