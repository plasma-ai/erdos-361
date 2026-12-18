module

public import Erdos361.Exact.TenExact
public import Erdos361.Exact.TenHigh
public import Erdos361.Exact.TenLowerHigh
import Erdos361.Exact.OuterPairs
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Exact maximum at seven tenths for multiples of 4620 -/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

/-- Every improvement would retain at least 6t sites through 33t - 1,
so the stability theorem for three tenths applies to its prefix. -/
theorem ten_high_exact :
    ∀ᶠ n in atTop, 4620 ∣ n → intervalMaximumSize (7 * n / 10) n = 14 * n / 55 + 1 := by
  filter_upwards [ten_stable 1000000, eventually_ge_atTop 110] with n hs hn
  intro hd
  have h110 := (by decide : 110 ∣ 4620).trans hd
  refine le_antisymm (intervalMaximumSize_le ?_) (ten_high_lower h110 hn)
  intro A hA ha
  obtain ⟨t, rfl⟩ := h110
  rw [show 7 * (110 * t) / 10 = 77 * t by omega] at hA
  rw [show 14 * (110 * t) / 55 = 28 * t by omega]
  by_contra! h
  let C := A ∩ Icc 1 (33 * t - 1)
  have hcard : 6 * t ≤ C.card := by
    have hN : 110 * t - (33 * t - 1) - 1 = 77 * t := by omega
    have hp := outer_pairs (N := 33 * t - 1) (n := 110 * t) (by omega) (by rwa [hN]) ha
    unfold C
    omega
  have hC : C ⊆ Icc 1 (33 * t) := inter_subset_right.trans (Icc_subset_Icc_right (by omega))
  have hav : Avoids C (110 * t) := fun B hb =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
  obtain ⟨D, hD, ht, hH⟩ := hs hd t rfl C hC hav hcard
  apply h.not_ge (ten_high_upper hA ha (by omega) hD ht ?_)
  exact (Nat.mul_le_mul_left _ (card_le_card
    (sdiff_subset_sdiff (Subset.refl _) (show C ⊆ A from inter_subset_left)))).trans hH

/-- The two counts share a common threshold. -/
theorem maximumSizeReal_tenths :
    ∀ᶠ n in atTop, 4620 ∣ n →
      maximumSizeReal (3 / 10) n = 3 * n / 55 + 5 ∧
      maximumSizeReal (7 / 10) n = 14 * n / 55 + 1 := by
  filter_upwards [maximumSizeReal_three_tenths, ten_high_exact] with n hl hh
  intro h
  refine ⟨hl h, ?_⟩
  have he : ⌊(7 / 10 : ℝ) * n⌋₊ = 7 * n / 10 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (7 * n) 10
  change intervalMaximumSize ⌊(7 / 10 : ℝ) * n⌋₊ n = _
  rw [he, hh h]

end Erdos361.Reciprocal
