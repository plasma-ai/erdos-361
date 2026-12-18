module

public import Erdos361.Exact.FinalSwitchFloors
import Erdos361.Exact.FourthLocalThirteenLowEdge
import all Erdos361.Exact.FifthThirteen
import Erdos361.Exact.FifthThirteenOccupancy
import Erdos361.Exact.FifthThirteenPartition
import Mathlib.Tactic.NormNum

/-! # The short order-thirteen count in the fourth band -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Above the strict count both active classes have twelve terms.
The partition with four ones and four twos limits the gain to four. -/
theorem fourth_local_thirteen_low {n N : ℕ} {A : Finset ℕ}
    (hd : 4620 ∣ n) (hp : ¬ 13 ∣ n) (hn : 10 ^ 24 ≤ n)
    (hl : 225 * n ≤ 1000 * N) (hu : 1000 * N ≤ 240 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 18 * (multiplesInInterval N 13 \ A).card ≤ n) :
    A.card ≤ finalRampCount 13 2 N n + 4 := by
  by_cases hs : A.card ≤ finalRampCount 13 2 N n + 4
  · exact hs
  have hsize : (∑ j ∈ range (2 + 1), (N - j * (n / 12)) / 13) ≤ A.card := by
    change finalRampCount 13 2 N n ≤ A.card
    omega
  have hs' : 3 * N ≤ 13 * A.card + 3 * (n / 12) + 300 := by
    norm_num only [sum_range_succ, sum_range_zero, Nat.reduceAdd, zero_add, zero_mul,
      one_mul, Nat.sub_zero] at hsize
    omega
  have he : 12 * (n / 12) = n := Nat.mul_div_cancel' ((by decide : 12 ∣ 4620).trans hd)
  have h13 : ¬ 13 ∣ 12 * (n / 12) := by rwa [he]
  have hav : Avoids A (12 * (n / 12)) := by rwa [he]
  have hedge := fourth_local_thirteen_edge h13 (by omega) (by omega) hav
    (by omega) hA Subset.rfl hs'
  have hclass := fifth_thirteen_coverage h13 hA (K := 2) (by omega) hedge
  have hmargin : 2 * (n / 12) + n / 12 / 10 ≤ N := by omega
  have hm := fifth_thirteen_many (by omega) (by decide : 2 ≤ 9) hmargin hA hclass hedge hsize
  have hpart := fifth_thirteen_partition_low h13 hmargin hA hav hedge hm
  have hzero := fifth_thirteen_zero (n / 12) hA
  have h := fifth_thirteen_count (M := N) (b := 4) hclass (by
    unfold FifthThirteenPartsLow at hpart
    norm_num only [sum_range_succ, sum_range_zero, Nat.reduceAdd]
    omega)
  change A.card ≤ (∑ j ∈ range (2 + 1), (N - j * (n / 12)) / 13) + 4
  exact_mod_cast h

end Erdos361.Reciprocal
