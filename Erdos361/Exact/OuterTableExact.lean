module

public import Erdos361.Exact.OuterStable
import Erdos361.Exact.OuterTableLocal
import Erdos361.Exact.OuterTableOdd
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact counts on an open outer band -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- The two floors can give different prefix lengths. Apply stability at
each length, stripping off the complementary pairs for the upper count. -/
theorem outer_table_exact {k : ℕ} {s : ℝ} (hk : 6 ≤ k) (hl : 1 / ((k : ℝ) + 1) < s)
    (hu : s < 1 / (k : ℝ)) (hc : OuterClassification k s) :
    ∀ᶠ n : ℕ in atTop, OuterTarget k n →
      maximumSizeReal s n = outerBandLow k s ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = outerBandHigh k s (n - ⌊(1 - s) * n⌋₊ - 1) n := by
  have hs : 0 < s := lt_trans (by positivity) hl
  have hs' : s < 1 / 2 := hu.trans_le
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 2 ≤ k by omega)))
  let M (n : ℕ) := ⌊s * n⌋₊
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl (Eventually.of_forall (Shared.abs_floor_sub_le hs.le))
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
  obtain ⟨δ, hδ, hodd⟩ := outer_table_odd (s := s) hk
  obtain ⟨ε, hε, hleft⟩ := outer_table_local hk hl hu hM
  obtain ⟨η, hη, hright⟩ := outer_table_local hk hl hu hN
  filter_upwards [hleft, hright, hodd, outer_moving hk hl hu hc hM (lt_min hε hδ),
    outer_moving hk hl hu hc hN (lt_min hη hδ), eventually_gt_atTop 0,
    hN.eventually (gt_mem_nhds hs')] with n hleft hright hodd hm hn hn₀ hhalf
  intro ht
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hlt : ⌊(1 - s) * n⌋₊ < n := (Nat.floor_lt' hn₀.ne').mpr
    (by simpa using mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn')
  have hroom : 2 * N n + 1 ≤ n := by
    have h : 2 * N n < n := by
      exact_mod_cast (show 2 * (N n : ℝ) < n by linarith [(div_lt_iff₀ hn').mp hhalf])
    omega
  obtain ⟨hlow, -, hrow⟩ := hleft ht
  obtain ⟨-, hhigh, hrow'⟩ := hright ht
  change intervalMaximumSize (M n) n = outerBandLow k s (M n) n ∧
    intervalMaximumSize ⌊(1 - s) * n⌋₊ n = outerBandHigh k s (N n) n
  rw [show ⌊(1 - s) * n⌋₊ = n - N n - 1 by unfold N; omega]
  refine ⟨le_antisymm (intervalMaximumSize_le ?_) hlow,
    le_antisymm (intervalMaximumSize_le ?_) hhigh⟩
  · intro A hA ha
    rcases le_total A.card (outerBandLow k s (M n) n) with h | h
    · exact h
    have hcomp : OuterCompetitive k s (M n) n A.card := fun r hr =>
      Or.inl ((le_sup (f := OuterRow.low k (M n) n) (mem_outerRows.mpr hr)).trans h)
    rcases hm ht A hA ha hcomp with ⟨r, hr, hh⟩ | ⟨hj, he, hd, hh⟩
    · exact (hrow r hr A ha (hh.trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le))).1 hA
    · exact (hodd ht hj he hd).1 A hA ha (hh.trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le))
  · intro A hA ha
    rcases le_total A.card (outerBandHigh k s (N n) n) with h | h
    · exact h
    let C := A ∩ Icc 1 (N n)
    have hCA : C ⊆ A := inter_subset_left
    have hav : Avoids C n := fun B hB =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans hCA))
    have hcomp : OuterCompetitive k s (N n) n C.card := by
      intro r hr
      right
      have hr' : r.high k (N n) n ≤ A.card :=
        (le_sup (f := OuterRow.high k (N n) n) (mem_outerRows.mpr hr)).trans h
      have hp := outer_pairs hroom hA ha
      unfold C
      omega
    have hholes (X : Finset ℕ) : ((X \ A).card : ℝ) ≤ ((X \ C).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff (Finset.Subset.refl _) hCA))
    rcases hn ht C inter_subset_right hav hcomp with ⟨r, hr, hh⟩ | ⟨hj, he, hd, hh⟩
    · exact (hrow' r hr A ha ((hholes _).trans (hh.trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le)))).2 hA
    · exact (hodd ht hj he hd).2 A hA ha ((hholes _).trans (hh.trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le)))

end Erdos361.Reciprocal
