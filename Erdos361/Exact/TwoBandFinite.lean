module

public import Erdos361.Exact.TwoBandWitness
import Erdos361.Exact.TwoBandLow
import Erdos361.Exact.TwoBandReflected
import Erdos361.Exact.OuterPairs
import Erdos361.Reciprocal.Upper

/-! # Exact counts from two-band stability at order seven -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Both columns leave enough terms through N to apply the
first-band density hypothesis to a maximizing set. -/
theorem two_band_finite {n N : ℕ} (hd : 420 ∣ n) (hn : 10 ^ 18 ≤ n)
    (hl : 282 * n ≤ 1000 * N) (hu : 1000 * N ≤ 300 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n →
      3 * (n / 7 - n / 8) ≤ A.card + (2 * (n / 7) - N) →
      10 ^ 12 * (Ioc (n / 8) (n / 7) \ A).card ≤ n) :
    intervalMaximumSize N n = twoBandLow N n ∧
      intervalMaximumSize (n - N - 1) n = twoBandHigh N n := by
  have hbase : 3 * (n / 7 - n / 8) ≤ (3 * n + 55) / 56 + 1 := by
    obtain ⟨w, rfl⟩ := hd
    omega
  constructor
  · have hw := two_band_low_lower hd hn hl hu
    refine le_antisymm ?_ hw
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider N n (by omega)
    have hh := hc A hA ha (by simp only [twoBandLow] at hw; split_ifs at hw <;> omega)
    have := two_band_low_upper hd hn hl hu hA ha hh
    omega
  · have hw := two_band_high_lower hd hn hl hu
    refine le_antisymm ?_ hw
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider (n - N - 1) n (by omega)
    have hpair := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    have hh := hc _ inter_subset_right hav (by unfold twoBandHigh at hw; omega)
    have hle : (Ioc (n / 8) (n / 7) \ A).card ≤ (Ioc (n / 8) (n / 7) \ (A ∩ Icc 1 N)).card :=
      card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left)
    have := two_band_high_upper hd hn hl hu hA ha (by omega)
    omega

end Erdos361.Reciprocal
