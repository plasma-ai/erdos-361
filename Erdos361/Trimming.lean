module

public import Erdos361.Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace Erdos361

/-- After discarding the first `t` positive integers, an avoiding set remains
whose size is within `t` of the maximum. -/
theorem exists_trimmed_avoiding (c : ℚ) {n : ℕ} (hn : 0 < n) (t : ℕ) :
    ∃ A ⊆ Finset.Icc (t + 1) ⌊c * n⌋₊, Avoids A n ∧ maximumSize c n ≤ A.card + t := by
  classical
  let candidates := ((Finset.Icc 1 ⌊c * n⌋₊).powerset).filter (fun A => Avoids A n)
  have hempty : (∅ : Finset ℕ) ∈ candidates := by
    simpa [candidates, Avoids] using hn.ne
  obtain ⟨S, hS, hmax⟩ := candidates.exists_mem_eq_sup ⟨∅, hempty⟩ Finset.card
  obtain ⟨hsub, havoid⟩ := Finset.mem_filter.mp hS
  have hSsub := Finset.mem_powerset.mp hsub
  refine ⟨S \ Finset.Icc 1 t, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxS, hxout⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxpos, hxle⟩ := Finset.mem_Icc.mp (hSsub hxS)
    have hxt : t < x := lt_of_not_ge fun h => hxout (Finset.mem_Icc.mpr ⟨hxpos, h⟩)
    exact Finset.mem_Icc.mpr ⟨hxt, hxle⟩
  · intro B hB
    exact havoid B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans
      Finset.sdiff_subset))
  · change candidates.sup Finset.card ≤ _
    rw [hmax]
    simpa [Nat.card_Icc] using Finset.card_le_card_sdiff_add_card (s := S) (t := Finset.Icc 1 t)

/-- A subset above the cutoff contributing the target sum has at most
`n / (t + 1)` summands. -/
theorem card_le_of_sum_eq {B : Finset ℕ} {t n : ℕ}
    (hlarge : ∀ b ∈ B, t < b) (htotal : ∑ b ∈ B, b = n) : B.card ≤ n / (t + 1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos t)).mpr
  calc
    B.card * (t + 1) = ∑ _b ∈ B, (t + 1) := by simp
    _ ≤ ∑ b ∈ B, b := Finset.sum_le_sum hlarge
    _ = n := htotal

/-- A fixed positive fraction cutoff bounds the lengths of the modular equations
by `⌊1 / a⌋₊`, independently of the target `n`. -/
theorem card_le_of_fractional_cutoff {B : Finset ℕ} {a : ℚ} {n : ℕ}
    (ha : 0 < a) (hn : 0 < n) (hlarge : ∀ b ∈ B, ⌊a * n⌋₊ < b)
    (htotal : ∑ b ∈ B, b = n) : B.card ≤ ⌊1 / a⌋₊ := by
  have hbound := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp (card_le_of_sum_eq hlarge htotal)
  have hcast : (B.card : ℚ) * (⌊a * n⌋₊ + 1 : ℚ) ≤ n := by exact_mod_cast hbound
  apply Nat.le_floor
  apply (le_div_iff₀ ha).mpr
  apply le_of_mul_le_mul_right (a := (n : ℚ)) _ (by exact_mod_cast hn)
  rw [mul_assoc, one_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (a * n)).le
    (Nat.cast_nonneg B.card)).trans hcast

/-- On the trimmed interval, avoidance can be tested using only bounded-size
subsets. The bound is uniform over every set above the same cutoff. -/
theorem avoids_iff_bounded_subsets {A : Finset ℕ} {t n : ℕ}
    (hlarge : ∀ a ∈ A, t < a) :
    Avoids A n ↔ ∀ B ∈ A.powerset, B.card ≤ n / (t + 1) → ∑ b ∈ B, b ≠ n := by
  constructor
  · exact fun h B hB _ => h B hB
  · intro h B hB hsum
    have hlargeB := fun b hb => hlarge b (Finset.mem_powerset.mp hB hb)
    exact h B hB (card_le_of_sum_eq hlargeB hsum) hsum

end Erdos361
