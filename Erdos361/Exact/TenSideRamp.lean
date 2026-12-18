module

public import Erdos361.Exact.TenSideRampFloors
public import Erdos361.Exact.ThirteenSideLower
import all Erdos361.Exact.ThirteenJoinFinite
import Erdos361.Exact.EighthJoinRank
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.NormNum

/-! # The order-thirteen counts between three tenths and eleven thirty-sixths -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- With few missing multiples of thirteen the short cutoff gains
at most four terms above the three strict progressions and class zero. -/
theorem ten_side_ramp_low {n N : ℕ} {A : Finset ℕ}
    (hd : 4620 ∣ n) (hn : 10 ^ 18 ≤ n)
    (hl : 300 * n ≤ 1000 * N) (hu : 1000 * N ≤ 310 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 12 * ((multiplesInInterval N 13 \ A).card + 1) ≤ n / 12) :
    ¬ 13 ∣ n ∧ A.card ≤ finalRampCount 13 3 N n + 4 := by
  have hp := thirteen_side_nondividing hn hl ha hh
  refine ⟨hp, ?_⟩
  by_contra! h
  have hs : 4 * N ≤ 13 * A.card + 6 * (n / 12) + 300 := by
    norm_num [finalRampCount, sum_range_succ] at h
    omega
  have hedge := thirteen_side_edge hd hp hl hu hA (Subset.refl _) ha hh hs
  have hcount := eighth_join_rank (l := 3) (by omega) hp (by omega)
    (by decide) (by omega) (by omega) hA ha hedge
  exact h.not_ge hcount

/-- Above the shorter prefix, complementary pairs leave enough terms
in the prefix to apply the same threshold estimate at eight labels. -/
theorem ten_side_ramp_high {n N : ℕ} {A : Finset ℕ}
    (hd : 4620 ∣ n) (hn : 10 ^ 18 ≤ n)
    (hl : 300 * n ≤ 1000 * N) (hu : 1000 * N ≤ 310 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 12 * ((multiplesInInterval N 13 \ (A ∩ Icc 1 N)).card + 1) ≤ n / 12) :
    ¬ 13 ∣ n ∧ A.card ≤ finalRampCount 13 8 (n - N - 1) n + 5 := by
  have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
  have hp := thirteen_side_nondividing hn hl hav hh
  refine ⟨hp, ?_⟩
  by_contra! h
  have hpair := outer_pairs (N := N) (by omega) hA ha
  have hs : 4 * N ≤ 13 * (A ∩ Icc 1 N).card + 6 * (n / 12) + 300 := by
    norm_num [finalRampCount, sum_range_succ] at h
    omega
  have hedge := thirteen_side_edge hd hp hl hu inter_subset_right inter_subset_left ha hh hs
  have hcount := eighth_join_rank (l := 8) (by omega) hp (by omega)
    (by decide) (by omega) (by omega) hA ha hedge
  exact h.not_ge hcount

end Erdos361.Reciprocal
