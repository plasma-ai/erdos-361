module

public import Erdos361.Exact.TenSideTransfer
import Erdos361.Exact.TenSideBand
import Erdos361.Exact.TenSideReflected
import Erdos361.Exact.TenSideRamp
import Erdos361.Exact.TenSideInterval
import Erdos361.Exact.TenLower
import Erdos361.Exact.TenLowerHigh
import Erdos361.Exact.OuterPairs
import Erdos361.Reciprocal.Upper
import Mathlib.Tactic.NormNum

/-! # Comparing the band construction with the ramp and the interval -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem ten_side_select {s l : ℝ} {B R Y : ℕ} (hB : B ≤ Y) (hR : l ≤ s → R ≤ Y)
    (h : s ≤ l ∧ Y ≤ B ∨ l ≤ s ∧ Y ≤ R) : Y = tenSideChoose s l B R := by
  unfold tenSideChoose
  split
  · rename_i hs
    exact le_antisymm (h.resolve_right (fun h => hs.not_ge h.1)).2 hB
  · rename_i hs
    have hr := hR (le_of_not_gt hs)
    split
    · rename_i hl
      exact le_antisymm (h.resolve_left (fun h => hl.not_ge h.1)).2 hr
    · exact le_antisymm (h.elim (fun h => le_max_of_le_left h.2)
        (fun h => le_max_of_le_right h.2)) (max_le hB hr)

/-- Both band witnesses work up to the fourth band. -/
private theorem ten_side_witness {n N : ℕ} (hd : 4620 ∣ n) (hn : 10 ^ 18 ≤ n)
    (hl : 3 * n ≤ 10 * N) (hu : 110 * N ≤ 34 * n) :
    3 * n / 55 + 5 ≤ intervalMaximumSize N n ∧
    n / 2 - N + 3 * n / 55 + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  have h110 := (by decide : 110 ∣ 4620).trans hd
  have h₁ := ten_lower_near (M := N) h110 (by omega) (by omega)
  have h₂ := ten_high_lower_near (M := n - N - 1) h110 (by omega) (by omega)
  simp only [tenLowerValue, ite_eq_left (show 3 * n / 10 - N ≤ 1 by omega)] at h₁
  exact ⟨h₁, by omega⟩

theorem ten_side_finite_free {s : ℝ} {n N : ℕ} (hd : 4620 ∣ n) (hp : ¬ 13 ∣ n)
    (hn : 10 ^ 18 ≤ n) (hl : 3 * n ≤ 10 * N) (hu : 110 * N ≤ 34 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n →
      TenSideNeed s (133 / 440) 4620 N n A → TenSideDense s (133 / 440) 4620 N n A) :
    intervalMaximumSize N n =
      tenSideChoose s (133 / 440) (3 * n / 55 + 5) (finalRampCount 13 3 N n + 4) ∧
    intervalMaximumSize (n - N - 1) n =
      tenSideChoose s (133 / 440) (n / 2 - N + 3 * n / 55 + 1)
        (finalRampCount 13 8 (n - N - 1) n + 5) := by
  obtain ⟨hw₁, hw₂⟩ := ten_side_witness hd hn hl hu
  constructor
  · have hr : finalRampCount 13 3 N n + 4 ≤ intervalMaximumSize N n :=
      thirteen_side_lower hd hp (by omega) (l := 3) (by decide) (by omega)
    apply ten_side_select hw₁ (fun _ => hr)
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider N n (by omega)
    have hneed : TenSideNeed s (133 / 440) 4620 N n A := by
      refine ⟨fun _ => by omega, fun _ => ?_⟩
      rw [ite_eq_left rfl]
      norm_num [finalRampCount, sum_range_succ] at hr
      omega
    rw [← he]
    rcases hc A hA ha hneed with ⟨hs, hh⟩ | ⟨hs, hh⟩
    · exact Or.inl ⟨hs, ten_side_band_lo hd (by omega) hu hA ha hh⟩
    · exact Or.inr ⟨hs, (ten_side_ramp_low hd hn (by omega) (by omega) hA ha hh).2⟩
  · have hr : finalRampCount 13 8 (n - N - 1) n + 5 ≤ intervalMaximumSize (n - N - 1) n :=
      thirteen_side_lower hd hp (by omega) (l := 8) (by decide) (by omega)
    apply ten_side_select hw₂ (fun _ => hr)
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider (n - N - 1) n (by omega)
    have hpair := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    have hneed : TenSideNeed s (133 / 440) 4620 N n (A ∩ Icc 1 N) := by
      refine ⟨fun _ => by omega, fun _ => ?_⟩
      rw [ite_eq_left rfl]
      norm_num [finalRampCount, sum_range_succ] at hr
      omega
    rw [← he]
    rcases hc _ inter_subset_right hav hneed with ⟨hs, hh⟩ | ⟨hs, hh⟩
    · refine Or.inl ⟨hs, ten_side_band_hi hd (by omega) hl hu hA ha ?_⟩
      exact (Nat.mul_le_mul_left _ (card_le_card
        (sdiff_subset_sdiff (Subset.refl _) inter_subset_left))).trans hh
    · exact Or.inr ⟨hs, (ten_side_ramp_high hd hn (by omega) (by omega) hA ha hh).2⟩

theorem ten_side_finite_div {s : ℝ} {n N : ℕ} (hd : 60060 ∣ n)
    (hn : 10 ^ 18 ≤ n) (hl : 3 * n ≤ 10 * N) (hu : 110 * N ≤ 34 * n)
    (hi : 67 / 220 ≤ s → 304 * n ≤ 1000 * N)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n →
      TenSideNeed s (67 / 220) 60060 N n A → TenSideDense s (67 / 220) 60060 N n A) :
    intervalMaximumSize N n =
      tenSideChoose s (67 / 220) (3 * n / 55 + 5)
        (N - n / 4 + 2 + triangularInverse (n - 3 * N + 2)) ∧
    intervalMaximumSize (n - N - 1) n =
      tenSideChoose s (67 / 220) (n / 2 - N + 3 * n / 55 + 1) (n / 4 + 1) := by
  have h := (by decide : 4620 ∣ 60060).trans hd
  obtain ⟨hw₁, hw₂⟩ := ten_side_witness h hn hl hu
  have hr (hs : 67 / 220 ≤ s) := ten_side_interval_lower h (by omega) (hi hs) (by omega)
  constructor
  · apply ten_side_select hw₁ (fun hs => (hr hs).1)
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider N n (by omega)
    have hneed : TenSideNeed s (67 / 220) 60060 N n A := by
      refine ⟨fun _ => by omega, fun hs => ?_⟩
      rw [ite_eq_right (by decide : (60060 : ℕ) ≠ 4620)]
      have := (hr hs).1
      omega
    rw [← he]
    rcases hc A hA ha hneed with ⟨hs, hh⟩ | ⟨hs, hh⟩
    · exact Or.inl ⟨hs, ten_side_band_lo h (by omega) hu hA ha hh⟩
    · exact Or.inr ⟨hs, ten_side_interval_low h (by omega) (hi hs) (by omega) hA ha hh⟩
  · apply ten_side_select hw₂ (fun hs => (hr hs).2)
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider (n - N - 1) n (by omega)
    have hpair := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    have hneed : TenSideNeed s (67 / 220) 60060 N n (A ∩ Icc 1 N) := by
      refine ⟨fun _ => by omega, fun hs => ?_⟩
      rw [ite_eq_right (by decide : (60060 : ℕ) ≠ 4620)]
      have := (hr hs).2
      omega
    rw [← he]
    rcases hc _ inter_subset_right hav hneed with ⟨hs, hh⟩ | ⟨hs, hh⟩
    · refine Or.inl ⟨hs, ten_side_band_hi h (by omega) hl hu hA ha ?_⟩
      exact (Nat.mul_le_mul_left _ (card_le_card
        (sdiff_subset_sdiff (Subset.refl _) inter_subset_left))).trans hh
    · refine Or.inr ⟨hs, ten_side_interval_high h (by omega) (hi hs) (by omega) hA ha ?_⟩
      rw [ite_eq_right (by decide : (60060 : ℕ) ≠ 4620)] at hh
      exact (Nat.mul_le_mul_left _ (card_le_card
        (sdiff_subset_sdiff (Subset.refl _) inter_subset_left))).trans hh

end Erdos361.Reciprocal
