module

public import Erdos361.Exact.FifthLower
public import Erdos361.Exact.FifthThirteenEdgeSites
import Erdos361.Exact.FifthThirteen
import Erdos361.Exact.FifthThirteenEdge
import Erdos361.Exact.FifthThirteenOccupancy
import Erdos361.Exact.FifthThirteenPartition
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Local bounds for the two nonzero progressions modulo thirteen

Only the multiples and the first progression in the short prefix
need a density hypothesis. They force the lower edge of every class.
A set at least as large as the strict model then has enough terms
in every active class for the partition inequalities.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The two missing-site budgets fit within the widths above the
last active thresholds at both cutoffs. -/
def FifthThirteenDense (A : Finset ℕ) (N n : ℕ) : Prop :=
  ∃ g : ℕ, 2 * (n / 12) + g ≤ N ∧ N + g < 3 * (n / 12) ∧
    1000000000 * ((fifthThirteenSites (n / 12) N 0 \ A).card + 100) ≤ g ∧
    1000000000 * ((fifthThirteenSites (n / 12) N 1 \ A).card + 100) ≤ g

theorem fifth_thirteen_local {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hp : ¬ 13 ∣ n) (hn : 100000000 ≤ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n) (hs : FifthThirteenDense A N n) :
    A.card ≤ fifthThirteen N n + 4 := by
  obtain ⟨g, hlow, hhigh, h0, h1⟩ := hs
  have he : 12 * (n / 12) = n := by omega
  have h13 : ¬ 13 ∣ 12 * (n / 12) := by rwa [he]
  have hav : Avoids A (12 * (n / 12)) := by rwa [he]
  have hedge := fifth_thirteen_edge h13 hlow hav h0 h1
  have hc := fifth_thirteen_coverage h13 hA (K := 2) (by omega) hedge
  by_contra! h
  have hsize : (∑ j ∈ Finset.range (2 + 1), (N - j * (n / 12)) / 13) ≤ A.card := by
    unfold fifthThirteen at h
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, zero_add,
      zero_mul, one_mul, Nat.sub_zero]
    omega
  have hm := fifth_thirteen_many (by omega : 1000000 ≤ g) (by decide : 2 ≤ 9)
    hlow hA hc hedge hsize
  exact h.not_ge (fifth_thirteen_upper hd hp hn hl hu hA hc
    (fifth_thirteen_partition_low h13 hlow hA hav hedge hm))

theorem fifth_thirteen_local_high {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hp : ¬ 13 ∣ n) (hn : 100000000 ≤ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n) (hs : FifthThirteenDense A N n) :
    A.card ≤ n / 2 - N + fifthThirteen N n + 1 := by
  obtain ⟨g, hlow, hhigh, h0, h1⟩ := hs
  have he : 12 * (n / 12) = n := by omega
  have h13 : ¬ 13 ∣ 12 * (n / 12) := by rwa [he]
  have hav : Avoids A (12 * (n / 12)) := by rwa [he]
  have hedge := fifth_thirteen_edge h13 hlow hav h0 h1
  have hc := fifth_thirteen_coverage h13 hA (K := 9) (by omega) hedge
  by_contra! h
  have hsize : (∑ j ∈ Finset.range (9 + 1), (n - N - 1 - j * (n / 12)) / 13) ≤ A.card := by
    unfold fifthThirteen at h
    have := fifth_thirteen_reflection hd hp hl hu
    norm_num only [Nat.reduceAdd]
    omega
  have hmargin : 9 * (n / 12) + g ≤ n - N - 1 := by omega
  have hm := fifth_thirteen_many (by omega : 1000000 ≤ g) (by decide : 9 ≤ 9)
    hmargin hA hc hedge hsize
  exact h.not_ge (fifth_thirteen_upper_high hd hp hn hl hu hA hc
    (fifth_thirteen_partition_high h13 hmargin hA hav hedge hm))

end Erdos361.Reciprocal
