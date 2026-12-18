module

public import Erdos361.Exact.SevenMoreFinite
import Erdos361.Exact.ThirdPlateauCount
import Erdos361.Exact.OuterPairs

/-!
# The two counts at the start of the order-seven interval

Both constructions attain their stated sizes. A competitive set
with a dense interval prefix loses one term when the midpoint
occurs. If the midpoint is absent, its outer pair is empty.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Both columns compare the same two integers after removing
the common additive terms. -/
theorem seven_right_finite {n N : ℕ} (hd : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hn : 1000000 ≤ n) (hl : 7 * n ≤ 20 * N) (hu : 5 * N ≤ 2 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → sevenMoreCount N n ≤ A.card →
      1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n ∨
      1000000 * (Ioc (n / 4) (n / 3) \ A).card ≤ n) :
    let R := max (n / 12 + 1) (sevenMoreCount N n)
    intervalMaximumSize N n = R + 2 ∧
      intervalMaximumSize (n - N - 1) n = n / 2 - N + R + 1 := by
  have h6 : 6 ∣ n := by omega
  obtain ⟨h₁, h₂⟩ := third_plateau_lower (N := N) hd (by omega) (by omega) (by omega)
  obtain ⟨h₃, h₄⟩ := seven_more_lower (N := N) h6 h7 (by omega) (by omega) (by omega)
  dsimp only
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) (by omega)
    intro A hA ha
    by_contra! h
    rcases hc A hA ha (by omega) with hg | hi
    · have := (seven_more_low_of_dense h6 hl (by omega) hA ha (by omega) hg).2
      omega
    · have := third_plateau_prefix hd hn hu hA (Subset.refl _) ha hi
      omega
  · refine le_antisymm (intervalMaximumSize_le ?_) (by omega)
    intro A hA ha
    by_contra! h
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    rcases hc _ inter_subset_right hav (by omega) with hg | hi
    · have := (seven_more_high_of_dense h6 hl (by omega) hA ha (by omega) hg).2
      omega
    · have hprefix := third_plateau_prefix hd hn hu inter_subset_right inter_subset_left ha hi
      split at hprefix
      · omega
      · rename_i hmid
        have hpair : n / 2 ∈ (Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
          rw [mem_filter, mem_Ioc, show n - n / 2 = n / 2 by omega]
          exact ⟨⟨by omega, le_rfl⟩, hmid, hmid⟩
        have := card_pos.mpr ⟨_, hpair⟩
        omega

end Erdos361.Reciprocal
