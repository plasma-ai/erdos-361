module

public import Erdos361.Exact.ThirteenJoinTransfer
public import Erdos361.Exact.FinalSwitchFloors
import Erdos361.Exact.EighthJoinThirteenEdge
import Erdos361.Exact.EighthJoinRank
import Erdos361.Exact.ThirteenSideLower
import Erdos361.Exact.ElevenExtendLow
import Erdos361.Exact.ThirdExtendUpper
import Erdos361.Exact.ThirdWitness
import Erdos361.Exact.OuterPairs
import Erdos361.Exact.CriticalMultiples
import Erdos361.Reciprocal.Upper

/-! # The interval and order-thirteen counts at eleven thirty-sixths -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem thirteen_side_nondividing {n N : ℕ} {A : Finset ℕ}
    (hn : 10 ^ 18 ≤ n) (hl : 300 * n ≤ 1000 * N) (ha : Avoids A n)
    (hh : 10 ^ 12 * ((multiplesInInterval N 13 \ A).card + 1) ≤ n / 12) : ¬ 13 ∣ n := by
  intro h13
  exact forbid_deficit_of_multiples (k := 4) (q := 13) (N := N) (by decide) ha
    (empty_subset _) (by simpa) (by simp; omega) (by omega) (by simp)

/-- A dense shorter prefix supplies the thresholds in both columns.
The size hypothesis includes the whole order-thirteen ramp. -/
theorem thirteen_side_edge {n N : ℕ} {A C : Finset ℕ}
    (hd : 4620 ∣ n) (hp : ¬ 13 ∣ n)
    (hl : 300 * n ≤ 1000 * N) (hu : 1000 * N ≤ 310 * n)
    (hC : C ⊆ Icc 1 N) (hCA : C ⊆ A) (ha : Avoids A n)
    (hh : 10 ^ 12 * ((multiplesInInterval N 13 \ C).card + 1) ≤ n / 12)
    (hs : 4 * N ≤ 13 * C.card + 6 * (n / 12) + 300) :
    ∀ y ∈ A, ∀ j : ℕ, j ≤ 12 → y ≡ j * (n / 12) [MOD 13] →
      j * (n / 12) ≤ y + (n / 12) / 1000 := by
  have he : 12 * (n / 12) = n := Nat.mul_div_cancel' (by omega)
  have hle : (multiplesInInterval N 13 \ A).card ≤ (multiplesInInterval N 13 \ C).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _) hCA)
  exact eighth_join_thirteen_edge (v := n / 12) (l := 3) (by rwa [he])
    (Or.inl rfl) (by omega) (by omega) (by rwa [he]) (by omega) hC hCA (by omega)

/-- Whichever count wins, a maximizer has a prefix dense enough
to apply one of the two upper bounds. -/
theorem thirteen_join_finite {n N : ℕ} (hd : 4620 ∣ n) (hn : 10 ^ 18 ≤ n)
    (hl : 305 * n ≤ 1000 * N) (hu : 1000 * N ≤ 306 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → N - n / 4 ≤ A.card → ThirteenJoinDense N n A) :
    let low := N - n / 4 + 2 + triangularInverse (n - 3 * N + 2)
    let high := n / 4 + 1
    intervalMaximumSize N n = (if 13 ∣ n then low else max (finalRampCount 13 3 N n + 4) low) ∧
    intervalMaximumSize (n - N - 1) n =
      (if 13 ∣ n then high else max (finalRampCount 13 8 (n - N - 1) n + 5) high) := by
  have h6 : 6 ∣ n := by omega
  have hN : N = n - (n - N - 1) - 1 := by omega
  dsimp only
  constructor
  · have hw := eleven_extend_low_lower (by omega) (by omega) hl (by omega)
    have hr (hp : ¬ 13 ∣ n) : finalRampCount 13 3 N n + 4 ≤ intervalMaximumSize N n :=
      thirteen_side_lower hd hp (by omega) (l := 3) (by decide) (by omega)
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider N n (by omega)
    rcases hc A hA ha (by omega) with hi | hh
    · have := eleven_extend_low_upper (by omega) (by omega) hl (by omega) hA ha hi
      split
      · omega
      · rename_i hp
        have := hr hp
        omega
    · have hp := thirteen_side_nondividing hn (by omega) ha hh
      have hr' := hr hp
      have hs : 4 * N ≤ 13 * A.card + 6 * (n / 12) + 300 := by
        norm_num [finalRampCount, sum_range_succ] at hr'
        omega
      have hedge := thirteen_side_edge hd hp (by omega) (by omega) hA (Subset.refl _) ha hh hs
      have hcount := eighth_join_rank (l := 3) (by omega) hp (by omega)
        (by decide) (by omega) (by omega) hA ha hedge
      rw [ite_eq_right hp]
      norm_num at hcount
      omega
  · have hw := third_witness h6 hN (by omega) (by omega) (by omega)
    have hr (hp : ¬ 13 ∣ n) :
        finalRampCount 13 8 (n - N - 1) n + 5 ≤ intervalMaximumSize (n - N - 1) n :=
      thirteen_side_lower hd hp (by omega) (l := 8) (by decide) (by omega)
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider (n - N - 1) n (by omega)
    have hpair := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    rcases hc _ inter_subset_right hav (by omega) with hi | hh
    · have hle : (Ioc (n / 4) N \ A).card ≤ (Ioc (n / 4) N \ (A ∩ Icc 1 N)).card :=
        card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left)
      have := eleven_extend_upper h6 (by omega) hN (by omega) hl (by omega) hA ha (by omega)
      split
      · omega
      · rename_i hp
        have := hr hp
        omega
    · have hp := thirteen_side_nondividing hn (by omega) hav hh
      have hr' := hr hp
      have hs : 4 * N ≤ 13 * (A ∩ Icc 1 N).card + 6 * (n / 12) + 300 := by
        norm_num [finalRampCount, sum_range_succ] at hr'
        omega
      have hedge := thirteen_side_edge hd hp (by omega) (by omega)
        inter_subset_right inter_subset_left ha hh hs
      have hcount := eighth_join_rank (l := 8) (by omega) hp (by omega)
        (by decide) (by omega) (by omega) hA ha hedge
      rw [ite_eq_right hp]
      norm_num at hcount
      omega

end Erdos361.Reciprocal
