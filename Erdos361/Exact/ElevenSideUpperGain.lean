module

public import Erdos361.Exact.ElevenSideUpperPartition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Partition bounds for the active order-eleven labels -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Partitions of ten bound the total gain by four, or three when
there are exactly three active nonzero labels. -/
theorem eleven_side_gain {m : ℕ} {e : ℕ → ℤ}
    (hm : m = 2 ∨ m = 3 ∨ m = 6 ∨ m = 7) (hf : ElevenSideFeasible m e) :
    (∑ i ∈ Finset.range m, e (i + 1)) ≤ if m = 3 then 3 else 4 := by
  rcases hm with rfl | rfl | rfl | rfl
  · have h112222 := hf 1 2 [1, 2, 2, 2] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have h1111222 := hf 1 2 [1, 1, 1, 2, 2] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    simp +decide [elevenCost, Finset.sum_range_succ] at h112222 h1111222 ⊢
    omega
  · have h12223 := hf 1 2 [2, 2, 3] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have h11233 := hf 1 2 [1, 3, 3] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    simp +decide [elevenCost, Finset.sum_range_succ] at h12223 h11233 ⊢
    omega
  · have h1333 := hf 1 3 [3, 3] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have h235 := hf 2 3 [5] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have h145 := hf 1 4 [5] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have h1126 := hf 1 2 [1, 6] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have h46 := hf 4 6 [] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    simp +decide [elevenCost, Finset.sum_range_succ] at h1333 h235 h145 h1126 h46 ⊢
    omega
  · have h1135 := hf 1 3 [1, 5] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have h235 := hf 2 3 [5] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have h55 := hf 5 5 [] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have h46 := hf 4 6 [] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have h127 := hf 1 2 [7] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have h37 := hf 3 7 [] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    simp +decide [elevenCost, Finset.sum_range_succ] at h1135 h235 h55 h46 h127 h37 ⊢
    omega

end Erdos361.Reciprocal
