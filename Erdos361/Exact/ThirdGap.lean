module

public import Erdos361.Exact.CriticalSeparation

/-!
# Two gaps forced by a dense interval near one third

A term below the interval can be completed by three of its members.
A term near five twelfths can be completed by two.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem third_gap_exclude {n N H y k : ℕ} {A : Finset ℕ}
    (ha : Avoids A n) (hy : y ∈ A) (hgap : y ∉ Finset.Ioc (n / 4) N)
    (hH : H = N - n / 4 - (A ∩ Finset.Ioc (n / 4) N).card)
    (hk : 2 ≤ k) (hlo : k * (n / 4 + H + k) ≤ n - y)
    (hhi : n - y + k * (k * (H + k)) ≤ k * N) : False := by
  obtain ⟨S, hS, _, hsum⟩ := exists_dense_interval_sum hk hH hlo hhi
  have hyS : y ∉ S := fun h => hgap (Finset.mem_inter.mp (hS h)).2
  apply ha (insert y S) (Finset.mem_powerset.mpr
    (Finset.insert_subset hy (hS.trans Finset.inter_subset_left)))
  rw [Finset.sum_insert hyS, hsum]
  have hpos := Nat.mul_pos (show 0 < k by omega) (show 0 < n / 4 + H + k by omega)
  omega

/-- The prefix has no intermediate terms, and a further gap above
five twelfths excludes sums used in the complementary pairs. -/
theorem third_gap_estimates {n N : ℕ} {A : Finset ℕ}
    (hnpos : 1000000 ≤ n) (hl : 13 * n ≤ 40 * N) (hr : 3 * N ≤ n)
    (ha : Avoids A n) (hh : 100000 * (Finset.Ioc (n / 4) N \ A).card ≤ n) :
    (∀ y ∈ A, 100 * y ≤ 3 * n ∨ 24 * n ≤ 100 * y) ∧
    (∀ y ∈ A, y < 5 * (n / 12) ∨ 5 * (n / 12) + 3 * (n / 100) + 3 < y) := by
  have hH : (Finset.Ioc (n / 4) N \ A).card = N - n / 4 -
      (A ∩ Finset.Ioc (n / 4) N).card := by
    have h := Finset.card_sdiff_add_card_inter (Finset.Ioc (n / 4) N) A
    rw [Finset.inter_comm, Nat.card_Ioc] at h
    omega
  constructor
  · intro y hy
    by_contra! h
    exact third_gap_exclude ha hy (by rw [Finset.mem_Ioc]; omega) hH
      (by decide : 2 ≤ 3) (by omega) (by omega)
  · intro y hy
    by_contra! h
    have h₁ : 40 * n ≤ 100 * y := by omega
    have h₂ : 100 * y ≤ 45 * n := by omega
    clear h
    exact third_gap_exclude ha hy (by rw [Finset.mem_Ioc]; omega) hH
      (by decide : 2 ≤ 2) (by omega) (by omega)

end Erdos361.Reciprocal
