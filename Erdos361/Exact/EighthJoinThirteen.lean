module

public import Erdos361.Exact.EighthJoinThirteenEdge
import Erdos361.Exact.EighthJoinRank
import Erdos361.Exact.EighthJoinRankFloors
import Erdos361.Exact.OuterPairs

/-!
# The order-thirteen competitor at 23/60

The larger of the two candidate counts exceeds the linear ramp
count at each cutoff. If it were attained by a set with a dense
zero class, the short prefix would force the lower edges of every
class. The rank bound and rounding losses then give a strict loss.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Both possible short-prefix counts force the order-thirteen
thresholds, including for members outside the short prefix. -/
private theorem eighth_join_edges {n N : ℕ} {A C : Finset ℕ}
    (hd : 4620 ∣ n) (hp : ¬ 13 ∣ n) (hn : 10 ^ 30 ≤ n)
    (hl : 382 * n ≤ 1000 * N) (hu : 1000 * N ≤ 384 * n)
    (hC : C ⊆ Icc 1 N) (hCA : C ⊆ A) (ha : Avoids A n)
    (hh : 10 ^ 30 * (multiplesInInterval N 13 \ C).card ≤ n)
    (hs : n / 12 ≤ C.card) (ht : N - 3 * n / 10 ≤ C.card) :
    ∀ y ∈ A, ∀ j : ℕ, j ≤ 12 → y ≡ j * (n / 12) [MOD 13] →
      j * (n / 12) ≤ y + (n / 12) / 1000 := by
  have he : 12 * (n / 12) = n := Nat.mul_div_cancel' (by omega)
  have hle : (multiplesInInterval N 13 \ A).card ≤ (multiplesInInterval N 13 \ C).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _) hCA)
  exact eighth_join_thirteen_edge (v := n / 12) (l := 4) (by rwa [he])
    (Or.inr rfl) (by omega) (by omega) (by rwa [he]) (by omega) hC hCA (by omega)

/-- Below the midpoint, the plateau or the rise strictly wins. -/
theorem eighth_join_thirteen_low {n N : ℕ} {A : Finset ℕ}
    (hd : 4620 ∣ n) (hp : ¬ 13 ∣ n) (hn : 10 ^ 30 ≤ n)
    (hl : 382 * n ≤ 1000 * N) (hu : 1000 * N ≤ 384 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 30 * (multiplesInInterval N 13 \ A).card ≤ n) :
    A.card < max (n / 12 + 3) (N - 3 * n / 10 + 5) := by
  by_contra! h
  have hedge := eighth_join_edges hd hp hn hl hu hA (Subset.refl _) ha hh (by omega) (by omega)
  have hcount := eighth_join_rank (l := 4) (by omega) hp (by omega)
    (by decide) (by omega) (by omega) hA ha hedge
  exact h.not_gt (lt_of_le_of_lt hcount (eighth_join_floor hd hp hn hl hu).1)

/-- Above the midpoint, complementary pairs supply the two
short-prefix lower bounds needed for the same edge argument. -/
theorem eighth_join_thirteen_high {n N : ℕ} {A : Finset ℕ}
    (hd : 4620 ∣ n) (hp : ¬ 13 ∣ n) (hn : 10 ^ 30 ≤ n)
    (hl : 382 * n ≤ 1000 * N) (hu : 1000 * N ≤ 384 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 30 * (multiplesInInterval N 13 \ (A ∩ Icc 1 N)).card ≤ n) :
    A.card < max (n / 2 - N + n / 12 + 2) (n / 5 + 1) := by
  by_contra! h
  have hpair := outer_pairs (N := N) (by omega) hA ha
  have hedge := eighth_join_edges hd hp hn hl hu inter_subset_right inter_subset_left ha hh
    (by omega) (by omega)
  have hcount := eighth_join_rank (l := 7) (by omega) hp (by omega)
    (by decide) (by omega) (by omega) hA ha hedge
  exact h.not_gt (lt_of_le_of_lt hcount (eighth_join_floor hd hp hn hl hu).2)

end Erdos361.Reciprocal
