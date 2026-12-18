module

public import Erdos361.Exact.Tenths
import Erdos361.Exact.Seven
import Erdos361.Exact.TenAlternatives
import Erdos361.Exact.TenRoundLower
import Erdos361.Exact.TenRoundHigh
import Erdos361.Exact.ElevenRamp
import Erdos361.Exact.OuterPairs
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Exact maxima at three tenths and seven tenths

On multiples of 420 the three-band construction wins at both cutoffs.
If eleven does not divide the target, the order-eleven construction
can tie at seven tenths. The other rows follow from the order-seven
window and the outer counts.
-/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

/-- A putative improvement at the higher cutoff has a prefix large
enough to apply the same alternatives as at the lower cutoff. -/
theorem tenths_tie :
    ∀ᶠ n in atTop, 420 ∣ n → ¬ 11 ∣ n →
      intervalMaximumSize (3 * n / 10) n = (3 * n + 280) / 55 ∧
      intervalMaximumSize (7 * n / 10) n = (14 * n + 85) / 55 := by
  filter_upwards [ten_alternatives, eventually_ge_atTop 440] with n hs hn
  intro hd h11
  have h10 := (by decide : 10 ∣ 420).trans hd
  have hl := ten_round_lower h10 hn
  have hu := ten_round_high_lower h10 hn
  obtain ⟨v, rfl⟩ := h10
  have he : 10 * v = 11 * (10 * v / 11) + 10 * v % 11 := by omega
  have hr : 10 * v % 11 ≤ 10 := by omega
  have hw : 10 * v / 11 + (v - 10 * v / 11) = v := by omega
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) hl
    intro A hA ha
    rw [show 3 * (10 * v) / 10 = 3 * v by omega] at hA
    by_contra! hbad
    rcases hs hd v rfl A ha A (Subset.refl _) hA (by omega) with ⟨D, hD, ht, hH⟩ | h
    · have := ten_round_upper he hr hw hA ha hD (by omega) hH
      omega
    · exact (eleven_ramp_three h11 hA ha h).not_ge hbad.le
  · refine le_antisymm (intervalMaximumSize_le ?_) (by omega)
    intro A hA ha
    rw [show 7 * (10 * v) / 10 = 7 * v by omega] at hA
    by_contra! hbad
    let C := A ∩ Icc 1 (3 * v - 1)
    have hc : C ⊆ Icc 1 (3 * v) := inter_subset_right.trans (Icc_subset_Icc_right (by omega))
    have hsize : 3 * (10 * v) / 55 ≤ C.card := by
      have hN : 10 * v - (3 * v - 1) - 1 = 7 * v := by omega
      have hp := outer_pairs (N := 3 * v - 1) (n := 10 * v) (by omega) (by rwa [hN]) ha
      unfold C
      omega
    rcases hs hd v rfl A ha C inter_subset_left hc hsize with ⟨D, hD, ht, hH⟩ | h
    · have := ten_round_high_upper he hr hw hA ha hD ht hH
      omega
    · exact hbad.not_ge (eleven_ramp_seven h11 hA ha h)

/-- The four rows of the table exhaust all sufficiently large targets. -/
theorem tenths_all :
    ∀ᶠ n in atTop,
      (maximumSizeReal (3 / 10) n, maximumSizeReal (7 / 10) n) = tenthsValues n := by
  filter_upwards [tenths_exact, seven_tenths, tenths_tie, eventually_gt_atTop 0]
    with n houter hseven htie hn
  by_cases h60 : 60 ∣ n
  · by_cases h420 : 420 ∣ n
    · by_cases h11 : 11 ∣ n
      · exact houter (Or.inr (by omega))
      obtain ⟨hl, hu⟩ := htie h420 h11
      have h₃ : ⌊(3 / 10 : ℝ) * n⌋₊ = 3 * n / 10 := by
        rw [div_mul_eq_mul_div]
        simpa using Nat.floor_div_eq_div (K := ℝ) (3 * n) 10
      have h₇ : ⌊(7 / 10 : ℝ) * n⌋₊ = 7 * n / 10 := by
        rw [div_mul_eq_mul_div]
        simpa using Nat.floor_div_eq_div (K := ℝ) (7 * n) 10
      change (intervalMaximumSize ⌊(3 / 10 : ℝ) * n⌋₊ n,
        intervalMaximumSize ⌊(7 / 10 : ℝ) * n⌋₊ n) = tenthsValues n
      simp only [tenthsValues, ite_eq_left h420, h₃, h₇, hl, hu]
    obtain ⟨hl, hu⟩ := hseven h60 (by omega)
    have hN : n - 7 * n / 10 - 1 = 3 * n / 10 - 1 := by omega
    rw [hl, hu]
    have hh : n / 2 - (3 * n / 10 - 1) = n / 5 + 1 := by omega
    simp only [tenthsValues, ite_eq_right h420, ite_eq_left h60, hN, hh, sevenCount]
    congr 1
    omega
  · exact houter (Or.inl h60)

end Erdos361.Reciprocal
