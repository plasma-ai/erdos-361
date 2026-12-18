module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinThirteen
import Erdos361.Exact.EighthPlateauFinite
import Erdos361.Exact.FifthRiseFinite
import Erdos361.Exact.FifthRiseReflected
import Erdos361.Exact.OuterPairs

/-! # Finite counts at the switch from the plateau to the order-five rise -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Each column takes the larger of its two interval constructions.
The order-thirteen progression falls strictly short in both columns. -/
theorem eighth_join_finite {n N : ℕ} (hd : 4620 ∣ n) (hn : 10 ^ 30 ≤ n)
    (hl : 382 * n ≤ 1000 * N) (hu : 1000 * N ≤ 384 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → n / 12 ≤ A.card → EighthJoinDense (10 ^ 30) N n A) :
    intervalMaximumSize N n = max (n / 12 + 3) (N - 3 * n / 10 + 5) ∧
      intervalMaximumSize (n - N - 1) n = max (n / 2 - N + n / 12 + 2) (n / 5 + 1) := by
  have hd' : 420 ∣ n := (by decide : 420 ∣ 4620).trans hd
  have hn' : 10 ^ 20 ≤ n := by omega
  have hl' : 3 * n ≤ 8 * N := by omega
  have hu' : 5 * N + 20 ≤ 2 * n := by omega
  obtain ⟨hlo, hhi⟩ := third_plateau_lower (n := n) (N := N) (by omega) (by omega)
    (by omega) (by omega)
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_)
      (max_le hlo (fifth_rise_lower hd' hn' hl' hu'))
    intro A hA ha
    by_contra! h
    obtain hplateau | hrise | ⟨hp, hh⟩ := or_assoc.mpr (hc A hA ha (by omega))
    · have := eighth_plateau_prefix hd' (by omega) (by omega) hA (Subset.refl _) ha
        (by omega) (by rcases hplateau with h | h <;> omega)
      omega
    · have := fifth_rise_low hd' hn' hl' hu' hA ha (by omega) (by omega)
      omega
    · exact h.not_ge (eighth_join_thirteen_low hd hp hn hl hu hA ha hh).le
  · refine le_antisymm (intervalMaximumSize_le ?_)
      (max_le hhi (fifth_rise_lower_high hd' hn' hl' hu'))
    intro A hA ha
    by_contra! h
    have hpairs := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    have hs : n / 12 ≤ (A ∩ Icc 1 N).card := by omega
    obtain hplateau | hrise | ⟨hp, hh⟩ := or_assoc.mpr (hc _ inter_subset_right hav hs)
    · have hpre := eighth_plateau_prefix hd' (by omega) (N := N) (by omega)
        inter_subset_right inter_subset_left ha hs (by rcases hplateau with h | h <;> omega)
      split at hpre
      · omega
      · rename_i hmid
        have hpair : n / 2 ∈ (Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
          rw [mem_filter, mem_Ioc, show n - n / 2 = n / 2 by omega]
          exact ⟨⟨by omega, le_rfl⟩, hmid, hmid⟩
        have := card_pos.mpr ⟨_, hpair⟩
        omega
    · have := fifth_rise_high hd' hn' hl' hu' hA ha (by omega)
      omega
    · exact h.not_ge (eighth_join_thirteen_high hd hp hn hl hu hA ha hh).le

end Erdos361.Reciprocal
