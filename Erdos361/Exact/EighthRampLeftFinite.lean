module

public import Erdos361.Exact.EighthRampExactFinite
import Erdos361.Exact.EighthPlateauFinite
import Erdos361.Exact.OuterPairs

/-! # Finite counts at the left endpoint of the order-eleven ramp -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The dense interval and order-eight band give the plateau bound.
The remaining possibility is a dense prefix of multiples of eleven. -/
theorem eighth_ramp_left_finite {n N : ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n)
    (hn : 10 ^ 10 ≤ n) (hl : 375 * n ≤ 1000 * N) (hu : 1000 * N ≤ 390 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → 4 * N ≤ 11 * (A.card + 100) + 6 * (n / 10) →
      10 ^ 12 * ((multiplesInInterval N 11 \ A).card + 1) ≤ n / 10 ∨
      10 ^ 10 * (Ioc (n / 4) (n / 3) \ A).card ≤ n ∨
      10 ^ 10 * (Ioc (n / 9) (n / 8) \ A).card ≤ n) :
    intervalMaximumSize N n = max (n / 12 + 3) (finalRampCount 11 3 N n + 3) ∧
    intervalMaximumSize (n - N - 1) n =
      max (n / 2 - N + n / 12 + 2) (finalRampCount 11 6 (n - N - 1) n + 4) := by
  obtain ⟨h₁, h₂⟩ := third_plateau_lower (n := n) (N := N)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨h₃, h₄⟩ := eighth_ramp_lower hd h11 (by omega) hl hu
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) (max_le h₁ h₃)
    intro A hA ha
    by_contra! h
    obtain ⟨hs, hbound⟩ := eighth_ramp_three hd h11 (by omega) hl hu hA ha (by omega)
    rw [inter_eq_left.mpr hA] at hs hbound
    rcases hc A hA ha hs with he | he
    · exact h.not_ge (le_max_of_le_right (hbound he))
    have := eighth_plateau_prefix hd hn (by omega) hA Subset.rfl ha (by omega) he
    omega
  · refine le_antisymm (intervalMaximumSize_le ?_) (max_le h₂ h₄)
    intro A hA ha
    by_contra! h
    obtain ⟨hs, hbound⟩ := eighth_ramp_six hd h11 (by omega) hl hu hA ha (by omega)
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    rcases hc _ inter_subset_right hav hs with he | he
    · exact h.not_ge (le_max_of_le_right (hbound he))
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hsize : n / 12 ≤ (A ∩ Icc 1 N).card := by omega
    have hprefix := eighth_plateau_prefix hd hn (by omega) inter_subset_right
      inter_subset_left ha hsize he
    split at hprefix
    · omega
    · rename_i hmid
      have hpair : n / 2 ∈ (Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
        rw [mem_filter, mem_Ioc, show n - n / 2 = n / 2 by omega]
        exact ⟨⟨by omega, le_rfl⟩, hmid, hmid⟩
      have := card_pos.mpr ⟨_, hpair⟩
      omega

end Erdos361.Reciprocal
