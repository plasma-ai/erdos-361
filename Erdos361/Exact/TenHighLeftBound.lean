module

public import Erdos361.Exact.TenHighDefs
import Erdos361.Exact.TenHighLeftRank

/-! # The two left partitions of eleven at seven tenths -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The counts on the lower sides obey the two constraints from
2 + 4 + 5 and 1 + 5 + 5. -/
theorem ten_high_left_bound {A : Finset ℕ} {t D : ℕ} (ha : Avoids A (110 * t))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hsize : ∀ j ∈ Icc 1 5, t / 2 ≤ (tenHighLo A t D j).card + 20 * D) :
    tenHighA A t D 2 + tenHighA A t D 4 + tenHighA A t D 5 ≤ 2 ∧
      tenHighA A t D 1 + 2 * tenHighA A t D 5 ≤ 3 := by
  have hsub (j : ℕ) : tenHighLo A t D j ⊆ A ∩ Icc (10 * j * t - D) (10 * j * t + t / 2) :=
    Subset.rfl
  have hbound (j : ℕ) : (tenHighLo A t D j).card ≤
      10 * j * t + t / 2 + 1 - (10 * j * t - D) := by
    simpa only [Nat.card_Icc] using card_le_card ((hsub j).trans inter_subset_right)
  have h₅ := hsize 5 (by decide)
  have c₅ := hbound 5
  unfold tenHighA
  constructor
  · have h₂ := hsize 2 (by decide)
    have h₄ := hsize 4 (by decide)
    have c₂ := hbound 2
    have c₄ := hbound 4
    have := ten_high_left_rank (i := 1) (j := 1) (k := 1) ha (hsub 2) (hsub 4) (hsub 5)
      (by omega) (by omega) (by omega) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
    omega
  · have h₁ := hsize 1 (by decide)
    have c₁ := hbound 1
    have := ten_high_left_rank (i := 1) (j := 2) (k := 0) ha (hsub 1) (hsub 5)
      (empty_subset (A ∩ Icc (55 * t) (55 * t))) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by omega) (by decide) (by omega)
    omega

end Erdos361.Reciprocal
