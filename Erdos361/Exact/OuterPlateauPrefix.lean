module

public import Erdos361.Exact.OuterPlateauDense

/-! # The prefix outside a dense interval on an outer plateau -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- An exceptional term away from either boundary can be completed
by m or m − 1 distinct terms in the dense interval. -/
theorem outer_plateau_prefix {A : Finset ℕ} {m n U V N T : ℕ}
    (hm : 7 ≤ m) (hn : n = (m + 1) * U) (hv : n = m * V)
    (hr : N + T ≤ 2 * U) (ha : Avoids A n)
    (hH : m * (m * ((Ioc U V \ A).card + m)) ≤ T) :
    ∀ y ∈ A, y ≤ N → y ≤ T ∨ (U ≤ y + T ∧ y ≤ V + T) := by
  intro y hy hN
  have hle : y ≤ n := by
    have h := Nat.mul_le_mul_right U (show 2 ≤ m + 1 by omega)
    omega
  have hno {j : ℕ} (hj : 2 ≤ j) (hk : j ≤ m) (hl : j * U + T ≤ n - y)
      (hu : n - y + T ≤ j * V) (hout : y ≤ U ∨ V < y) : False := by
    obtain ⟨S, hS, _, hs⟩ := outer_plateau_dense hH hj hk hl hu
    have hyS : y ∉ S := by
      intro h
      have := mem_Ioc.mp (mem_inter.mp (hS h)).2
      omega
    apply ha (insert y S) (mem_powerset.mpr (insert_subset hy (hS.trans inter_subset_left)))
    rw [sum_insert hyS, hs]
    omega
  rw [Nat.succ_mul] at hn
  by_cases h : y ≤ T
  · exact Or.inl h
  right
  constructor
  · by_contra! h'
    exact hno (j := m) (by omega) le_rfl (by omega) (by omega) (by omega)
  · by_contra! h'
    have hU := congrArg (· * U) (show m - 1 + 1 = m by omega)
    have hV := congrArg (· * V) (show m - 1 + 1 = m by omega)
    simp only [Nat.succ_mul] at hU hV
    exact hno (j := m - 1) (by omega) (by omega) (by omega) (by omega) (by omega)

end Erdos361.Reciprocal
