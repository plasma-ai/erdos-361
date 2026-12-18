module

public import Erdos361.Exact.TwoBandRightCounts
public import Erdos361.Exact.TwoBandDensity
import Erdos361.Exact.TwoBandRightRamp
import Erdos361.Exact.TwoBandRightTen
import Erdos361.Exact.TwoBandWitness
import Erdos361.Exact.TwoBandLow
import Erdos361.Exact.TwoBandReflected
import Erdos361.Exact.ElevenSideLower
import Erdos361.Exact.TenLowerHigh
import Erdos361.Exact.OuterPairs
import Erdos361.Reciprocal.Upper

/-! # Finite counts above two sevenths, including both endpoint alternatives -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem two_band_right_select {s : ℝ} {n Y R T X : ℕ}
    (hY : Y ≤ X) (hR : s = 83 / 280 → ¬ 11 ∣ n → R ≤ X)
    (hT : s = 921 / 3080 → 11 ∣ n → T ≤ X)
    (h : X ≤ Y ∨ (s = 83 / 280 ∧ ¬ 11 ∣ n ∧ X ≤ R) ∨
      (s = 921 / 3080 ∧ 11 ∣ n ∧ X ≤ T)) :
    X = twoBandRightChoose s n Y R T := by
  unfold twoBandRightChoose
  apply le_antisymm
  · rcases h with h | ⟨hs, hp, h⟩ | ⟨hs, hp, h⟩
    · split_ifs <;> omega
    · rw [ite_eq_left ⟨hs, hp⟩]
      exact le_max_of_le_right h
    · rw [ite_eq_right (fun h => h.2 hp), ite_eq_left ⟨hs, hp⟩]
      exact le_max_of_le_right h
  · split
    · rename_i h
      exact max_le hY (hR h.1 h.2)
    · split
      · rename_i h
        exact max_le hY (hT h.1 h.2)
      · exact hY

theorem two_band_right_finite {s : ℝ} {n N : ℕ} (hd : 420 ∣ n) (hn : 10 ^ 18 ≤ n)
    (hl : 2 * n ≤ 7 * N) (hu : 10000 * N ≤ 2995 * n)
    (hr : s = 83 / 280 → 295 * n ≤ 1000 * N ∧ 1000 * N ≤ 299 * n)
    (ht : s = 921 / 3080 → 298 * n ≤ 1000 * N)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → 3 * n ≤ 56 * (A.card + 1) → TwoBandDense s N n A) :
    intervalMaximumSize N n = twoBandRightLow s N n ∧
    intervalMaximumSize (n - N - 1) n = twoBandRightHigh s (n - N - 1) n := by
  have hd' (hp : 11 ∣ n) : 4620 ∣ n :=
    (show Nat.Coprime 420 11 by decide).mul_dvd_of_dvd_of_dvd hd hp
  have hl' : 282 * n ≤ 1000 * N := by omega
  have hu' : 1000 * N ≤ 300 * n := by omega
  have hz : 2 * (n / 7) - N = 0 := by omega
  constructor
  · have hw : (3 * n + 55) / 56 + 4 ≤ intervalMaximumSize N n := by
      simpa [twoBandLow, hz] using two_band_low_lower hd hn hl' hu'
    rw [twoBandRightLow]
    apply two_band_right_select hw
    · intro _ hp
      exact eleven_side_lower hd hp (by omega) (l := 2) (by decide) (by omega)
    · intro hs hp
      exact two_band_right_ten_lower (hd' hp) hn (ht hs) hu
    · obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider N n (by omega)
      rw [← he]
      rcases hc A hA ha (by omega) with hh | ⟨hs, hp, hh⟩ | ⟨hs, hp, hh⟩
      · left
        simpa [twoBandLow, hz] using two_band_low_upper hd hn hl' hu' hA ha hh
      · exact Or.inr (Or.inl ⟨hs, hp,
          two_band_right_ramp_low hd hp (hr hs).1 (hr hs).2 hA ha hh⟩)
      · exact Or.inr (Or.inr ⟨hs, hp, two_band_right_ten_low (hd' hp) hn (ht hs) hu hA ha hh⟩)
  · have hw : n / 2 - N + (3 * n + 55) / 56 + 1 ≤ intervalMaximumSize (n - N - 1) n := by
      simpa [twoBandHigh, hz] using two_band_high_lower hd hn hl' hu'
    rw [twoBandRightHigh, show n - (n - N - 1) - 1 = N by omega]
    apply two_band_right_select hw
    · intro _ hp
      exact eleven_side_lower hd hp (by omega) (l := 7) (by decide) (by omega)
    · intro _ hp
      have h110 := (by decide : 110 ∣ 4620).trans (hd' hp)
      have := ten_high_lower_near (M := n - N - 1) h110 (by omega) (by omega)
      omega
    · obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider (n - N - 1) n (by omega)
      have hpair := outer_pairs (N := N) (by omega) hA ha
      have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
        ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
      rw [← he]
      rcases hc _ inter_subset_right hav (by omega) with hh | ⟨hs, hp, hh⟩ | ⟨hs, hp, hh⟩
      · have hle : 10 ^ 12 * (Ioc (n / 8) (n / 7) \ A).card ≤ n :=
          (Nat.mul_le_mul_left _ (card_le_card
            (sdiff_subset_sdiff (Subset.refl _) inter_subset_left))).trans hh
        left
        simpa [twoBandHigh, hz] using two_band_high_upper hd hn hl' hu' hA ha hle
      · exact Or.inr (Or.inl ⟨hs, hp,
          two_band_right_ramp_high hd hp (hr hs).1 (hr hs).2 hA ha hh⟩)
      · exact Or.inr (Or.inr ⟨hs, hp, two_band_right_ten_high (hd' hp) hn (ht hs) hu hA ha hh⟩)

end Erdos361.Reciprocal
