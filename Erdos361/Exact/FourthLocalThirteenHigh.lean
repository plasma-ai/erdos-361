module

public import Erdos361.Exact.FinalSwitchFloors
import Erdos361.Exact.FourthLocalThirteenLowEdge
import all Erdos361.Exact.FifthThirteen
import Erdos361.Exact.FifthThirteenEdgeLabels
import Erdos361.Exact.FifthThirteenOccupancy
import Erdos361.Exact.FifthThirteenPartition
import Erdos361.Exact.OuterPairs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reflected order-thirteen bound below one quarter

Complementary pairs force the short prefix to be large whenever
the reflected count reaches the strict model. The prefix then
forces the lower edges of all ten active classes. The seven
partition inequalities bound their combined excess by five.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem fourth_local_thirteen_floor (M n : ℕ) :
    10 * M ≤ 13 * finalRampCount 13 9 M n + 45 * (n / 12) + 120 := by
  have h : ∑ _j ∈ range 10, M ≤
      ∑ j ∈ range 10, (13 * ((M - j * (n / 12)) / 13) + j * (n / 12) + 12) :=
    sum_le_sum fun j _ => by omega
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
    show (∑ j ∈ range 10, j) = 45 by decide, sum_const, sum_const, card_range,
    smul_eq_mul, smul_eq_mul] at h
  exact h

theorem fourth_local_thirteen_high {n N : ℕ} {A : Finset ℕ}
    (hd : 4620 ∣ n) (hp : ¬ 13 ∣ n) (hn : 10 ^ 24 ≤ n)
    (hl : 225 * n ≤ 1000 * N) (hu : 1000 * N ≤ 240 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 18 * (multiplesInInterval N 13 \ A).card ≤ n) :
    A.card ≤ finalRampCount 13 9 (n - N - 1) n + 5 := by
  by_cases hs : finalRampCount 13 9 (n - N - 1) n ≤ A.card
  · have he : 12 * (n / 12) = n := by omega
    have h13 : ¬ 13 ∣ 12 * (n / 12) := by rwa [he]
    have hav : Avoids A (12 * (n / 12)) := by rwa [he]
    have hsize : 3 * N ≤ 13 * (A ∩ Icc 1 N).card + 3 * (n / 12) + 300 := by
      have := outer_pairs (N := N) (by omega) hA ha
      have := fourth_local_thirteen_floor (n - N - 1) n
      omega
    have hedge := fourth_local_thirteen_edge h13 (by omega) (by omega) hav
      (by omega) inter_subset_right inter_subset_left hsize
    have hc := fifth_thirteen_coverage h13 hA (K := 9) (by omega) hedge
    have hmargin : 9 * (n / 12) + n / 12 / 10 ≤ n - N - 1 := by omega
    have hm := fifth_thirteen_many (by omega) (by decide : 9 ≤ 9) hmargin hA hc hedge hs
    have hpart := fifth_thirteen_partition_high h13 hmargin hA hav hedge hm
    have hzero := fifth_thirteen_zero (n / 12) hA
    have h := fifth_thirteen_count (M := n - N - 1) (b := 5) hc (by
      unfold FifthThirteenPartsHigh at hpart
      norm_num only [sum_range_succ, sum_range_zero, Nat.reduceAdd]
      omega)
    change A.card ≤ (∑ j ∈ range (9 + 1), (n - N - 1 - j * (n / 12)) / 13) + 5
    exact_mod_cast h
  · omega

end Erdos361.Reciprocal
