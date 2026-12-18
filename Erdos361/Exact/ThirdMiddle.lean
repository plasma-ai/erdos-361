module

public import Erdos361.Reciprocal.Definitions
import Erdos361.Exact.RestrictedSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The middle terms below one third and the midpoint -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- An excess of middle terms supplies either four summands for the target
or, if the midpoint is present, two more terms for the other half. -/
theorem third_middle {n V : ℕ} {A C : Finset ℕ} (hn : 6 ∣ n) (hnpos : 10000 ≤ n)
    (hv : 29 * n ≤ 100 * V) (hv' : 3 * V ≤ n) (ha : Avoids A n)
    (hC : C ⊆ A) (hcv : C ⊆ Finset.Icc 1 V) (hlo : ∀ y ∈ C, 24 * n ≤ 100 * y) :
    C.card + (if n / 2 ∈ A then 1 else 0) + n / 2 ≤ V + n / 4 + 2 := by
  by_contra! h
  have hsum (B : Finset ℕ) (hB : B ⊆ C) :
      B.card * (24 * n) ≤ 100 * ∑ y ∈ B, y := by
    have hle := Finset.sum_le_sum (s := B) (f := fun _ => 24 * n) (g := fun y => 100 * y)
      (fun y hy => hlo y (hB hy))
    rwa [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hle
  split at h
  · rename_i hmid
    have hupper (B : Finset ℕ) (hB : B ⊆ C) (hc : B.card = 2 - 1) :
        n / 2 ≤ V + ∑ y ∈ B, y := by
      have := hsum B hB
      rw [hc] at this
      omega
    obtain ⟨B, hB, _, hs⟩ := exists_restricted_sum (s := n / 2) (j := 2) hcv
      (by decide) (by omega) (by omega) hupper
    have hnot : n / 2 ∉ B := fun hx => by
      have := (Finset.mem_Icc.mp (hcv (hB hx))).2
      omega
    apply ha (insert (n / 2) B) (Finset.mem_powerset.mpr (Finset.insert_subset hmid (hB.trans hC)))
    rw [Finset.sum_insert hnot, hs]
    omega
  · have hupper (B : Finset ℕ) (hB : B ⊆ C) (hc : B.card = 4 - 1) :
        n ≤ V + ∑ y ∈ B, y := by
      have := hsum B hB
      rw [hc] at this
      omega
    obtain ⟨B, hB, _, hs⟩ := exists_restricted_sum (s := n) (j := 4) hcv
      (by decide) (by omega) (by omega) hupper
    exact ha B (Finset.mem_powerset.mpr (hB.trans hC)) hs

end Erdos361.Reciprocal
