module

public import Erdos361.Exact.SevenFinite
public import Erdos361.Exact.BandCountExact
import Erdos361.Exact.BandHighLower
import Erdos361.Exact.BandHighUpper
import Erdos361.Exact.SevenLower
import Erdos361.Exact.SevenLowerHigh
import Erdos361.Exact.SevenUpper
import Erdos361.Exact.SevenUpperHigh
import Erdos361.Exact.OuterPairs

/-!
# The order-seven and interval counts near 37/150

The finite comparison needs just one density condition for each
competitive prefix. The two constructions use different corrections,
so the maximum is taken separately at the two cutoffs.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The two sets of sites whose missing terms control the upper bounds. -/
def SevenJoinDense (N n : ℕ) (C : Finset ℕ) : Prop :=
  3125 * ((Ioc (n / 5) N \ C).card + 1) + n / 5 + (n - 4 * N) ≤ N ∨
    1000000 * ((multiplesInInterval N 7 \ C).card + 100) ≤ n

private theorem seven_join_room {U z H N : ℕ} (h : 3125 * (H + 1) + U + z ≤ N) :
    U + z + 5 * (4 * (4 * (H + 4) + 2)) + 4 * H + 4 * 5 / 2 ≤ N := by
  change U + z + 5 * (4 * (4 * (H + 4) + 2)) + 4 * H + 10 ≤ N
  linarith only [h, Nat.zero_le H]

theorem seven_join_count {N n : ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hlo : 245 * n ≤ 1000 * N) (hhi : 4 * N ≤ n) (hn : 1000000 ≤ n)
    (hclose : ∀ C ⊆ Icc 1 N, Avoids C n → N - n / 5 ≤ C.card → SevenJoinDense N n C) :
    intervalMaximumSize N n = max (sevenCount N n + 3)
      (N - n / 5 + 2 + triangularInverse (n - 4 * N + 5)) ∧
    intervalMaximumSize (n - N - 1) n =
      max (n / 2 - N + sevenCount N n + 1) (n / 2 - n / 5 + 1) := by
  have hl : 20 * n ≤ 100 * N := by omega
  have hu : 100 * N ≤ 31 * n := by omega
  have h5 : n = (4 + 1) * (n / 5) := by omega
  have h2 : n = 2 * (n / 2) := by omega
  let L := triangularInverse (n - 4 * N + 5)
  have ⟨ha, hb⟩ := triangularInverse_spec (n - 4 * N + 5)
  have ht : L * (L + 1) / 2 < n - 4 * N + (4 - 1) * 4 / 2 := by unfold L; omega
  obtain ⟨hk, hv, hL⟩ := band_fits (by decide : 2 ≤ 4) h5 hhi (by omega) ht
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) (max_le
      (seven_lower h60 h7 hl hu (by omega)) ?_)
    · intro A hA hav
      by_contra! h
      have hx := lt_of_le_of_lt (le_max_left _ _) h
      have hy := lt_of_le_of_lt (le_max_right _ _) h
      rcases hclose A hA hav (by omega) with hroom | hholes
      · let H := (Ioc (n / 5) N \ A).card
        change 3125 * (H + 1) + n / 5 + (n - 4 * N) ≤ N at hroom
        have hbound := band_upper (k := 4) (u := n / 5) (L := L)
          (H := H) (B := 4 * (4 * (H + 4) + 2)) (by decide) h5
          (Nat.add_sub_of_le hhi).symm hA hav rfl rfl (seven_join_room hroom) (by unfold L; omega)
        unfold L at hbound
        omega
      · unfold sevenCount at hx
        have hc := seven_bounds h7 hl hu hA hav (by omega) hholes
        exact hx.not_ge (seven_upper h60 h7 hl hu (by omega) hA hav hc)
    · have h := band_lower (by decide : 2 ≤ 4) h5 hk hv hhi hL ht
      unfold L at h
      omega
  · refine le_antisymm (intervalMaximumSize_le ?_) (max_le
      (seven_lower_high h60 h7 hl hu (by omega))
      (band_high_lower (by decide : 3 ≤ 4) h5 h2 (by omega) hhi))
    intro A hA hav
    by_contra! h
    have hx := lt_of_le_of_lt (le_max_left _ _) h
    have hy := lt_of_le_of_lt (le_max_right _ _) h
    let C := A ∩ Icc 1 N
    have hp := outer_pairs (N := N) (by omega) hA hav
    have hc : Avoids C n := fun B hB =>
      hav B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
    rcases hclose C inter_subset_right hc (by unfold C; omega) with hroom | hholes
    · have hsub : (Ioc (n / 5) N \ A).card ≤ (Ioc (n / 5) N \ C).card :=
        card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left)
      exact hy.not_ge (band_high_upper (k := 4) (u := n / 5) (by decide) rfl h2 hhi
        (by simp [show n % 5 = 0 by omega]) hA hav (by omega))
    · unfold sevenCount at hx
      have hclass := seven_bounds h7 hl hu inter_subset_right hc (by omega) hholes
      exact hx.not_ge (seven_upper_high h60 h7 hl hu (by omega) hA hav hclass)

end Erdos361.Reciprocal
