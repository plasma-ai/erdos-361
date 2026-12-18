module

public import Erdos361.Exact.OuterOddDense

/-! # Localizing the terms in a dense odd prefix -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The two cutoffs differ by one. Doubling the margin absorbs that
rounding error in sums of k terms. -/
theorem outer_odd_prefix {k n U D N T : ℕ} {A : Finset ℕ}
    (hk : 6 ≤ k) (hke : 2 ∣ k) (hn : n = (k + 2) * U) (hu : U = (k + 1) * D)
    (hN : U + 2 * D ≤ N + 1) (hN' : N ≤ U + 2 * D) (ha : Avoids A n)
    (hT : T ≤ D)
    (hH : 10 * (k + 2) * ((k + 2) * (((Ioc U N).filter (fun x => x % 2 = 1) \ A).card +
      k + 2)) ≤ T) :
    (∀ x ∈ A, x ≤ N → x % 2 = 1 → U ≤ x + 2 * T) ∧
    (∀ x ∈ A, x ≤ N → x % 2 = 0 → x ≤ 2 * D + 2 * T) := by
  have hkT : k + 2 ≤ T := by
    refine le_trans ?_ hH
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hne : n % 2 = 0 := by
    rw [hn, Nat.mul_mod, show (k + 2) % 2 = 0 by omega]
    simp
  have hscale := (Nat.mul_le_mul_right D (show 7 ≤ k + 1 by omega)).trans_eq hu.symm
  have hn' := (Nat.mul_le_mul_right U (show 8 ≤ k + 2 by omega)).trans_eq hn.symm
  have hu' := hu
  rw [Nat.succ_mul] at hu'
  have h₁ : (k + 1) * U + U = n := by rw [← Nat.succ_mul, hn]
  have h₂ : k * U + 2 * U = n := by rw [← Nat.add_mul, hn]
  have hlo₁ := Nat.mul_le_mul_left (k + 1) hN
  have hlo₂ := Nat.mul_le_mul_left k hN
  rw [Nat.mul_add, Nat.mul_left_comm (k + 1) 2, ← hu, Nat.mul_succ] at hlo₁
  rw [Nat.mul_add, Nat.mul_left_comm k 2, Nat.mul_succ] at hlo₂
  have hno (j x : ℕ) (hx : x ∈ A) (hr : x ≤ N) (hj : 2 ≤ j) (hj' : j ≤ k + 2)
      (hl : j * U + T ≤ n - x) (hh : n - x + T ≤ j * N)
      (hy : (n - x) % 2 = j % 2) (hout : x ≤ U ∨ x % 2 = 0) : False := by
    obtain ⟨S, hS, _, hs⟩ := outer_odd_dense hH hj hj' hl hh hy
    have hxS : x ∉ S := by
      intro h
      obtain ⟨hi, ho⟩ := mem_filter.mp (mem_inter.mp (hS h)).2
      have := mem_Ioc.mp hi
      omega
    apply ha (insert x S) (mem_powerset.mpr (insert_subset hx (hS.trans inter_subset_left)))
    rw [sum_insert hxS, hs]
    omega
  constructor
  · intro x hx hr ho
    by_contra! h
    exact hno (k + 1) x hx hr (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inl (by omega))
  · intro x hx hr he
    by_contra! h
    exact hno k x hx hr (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr he)

end Erdos361.Reciprocal
