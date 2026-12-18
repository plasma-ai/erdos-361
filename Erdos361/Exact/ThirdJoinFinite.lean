module

public import Erdos361.Exact.ThirdJoinTransfer
public import Erdos361.Exact.BandCountExact
public import Erdos361.Exact.SevenFinite
import Erdos361.Exact.ThirdExtendUpper
import Erdos361.Exact.ThirdWitness
import Erdos361.Exact.SevenLower
import Erdos361.Exact.SevenLowerHigh
import Erdos361.Exact.SevenUpper
import Erdos361.Exact.SevenUpperHigh
import Erdos361.Exact.OuterPairs
import Erdos361.Reciprocal.Upper

/-!
# Comparing the two constructions at nineteen sixtieths

In either column a maximizing set must reach the interval count.
If its prefix instead fills the multiples of seven, then seven
cannot divide the target and the order-seven bound applies.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem third_join_nondividing {n N : ℕ} {C : Finset ℕ}
    (hl : 20 * n ≤ 100 * N) (ha : Avoids C n)
    (hh : 10 ^ 10 * ((multiplesInInterval N 7 \ C).card + 100) ≤ n) : ¬ 7 ∣ n := by
  intro h7
  have h := seven_forbid hl ha (by omega) (empty_subset _) (by simp)
  exact h (by simp [dvd_mul_of_dvd_right h7])

/-- The two upper bounds use the density alternative on the same
prefix, even when the original set extends above the midpoint. -/
theorem third_join_finite {n N : ℕ} (hd : 60 ∣ n) (hn : 100000000 ≤ n)
    (hl : 3165 * n ≤ 10000 * N) (hu : 100 * N ≤ 32 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → N - n / 4 ≤ A.card → ThirdJoinDense N n A) :
    let low := N - n / 4 + 2 + triangularInverse (n - 3 * N + 2)
    let high := n / 4 + 1
    intervalMaximumSize N n = (if 7 ∣ n then low else max (sevenCount N n + 3) low) ∧
    intervalMaximumSize (n - N - 1) n =
      (if 7 ∣ n then high else max (n / 2 - N + sevenCount N n + 1) high) := by
  let L := triangularInverse (n - 3 * N + 2)
  have h6 : 6 ∣ n := by omega
  have h4 : n = (3 + 1) * (n / 4) := by omega
  have hlo : 20 * n ≤ 100 * N := by omega
  have hhi : 3 * N ≤ n := by omega
  obtain ⟨htri, hnext⟩ := triangularInverse_spec (n - 3 * N + 2)
  have ht : L * (L + 1) / 2 < n - 3 * N + (3 - 1) * 3 / 2 := by unfold L; omega
  obtain ⟨hk, hv, hL⟩ := band_fits (by decide : 2 ≤ 3) h4 hhi (by omega) ht
  have hlow := band_lower (by decide : 2 ≤ 3) h4 hk hv hhi hL ht
  have hN : N = n - (n - N - 1) - 1 := by omega
  have hhigh := third_witness h6 hN (by omega) (by omega) hhi
  dsimp only
  constructor
  · obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider N n (by omega)
    have hseven (h7 : ¬ 7 ∣ n) := third_join_seven_lower hd h7 hlo hu (by omega)
    rcases hc A hA ha (by omega) with hi | hh
    · have hbound := band_upper (k := 3) (u := n / 4) (L := L)
        (H := (Ioc (n / 4) N \ A).card) (B := 3 * (3 * ((Ioc (n / 4) N \ A).card + 3) + 2))
        (by decide) h4 (Nat.add_sub_of_le hhi).symm hA ha rfl rfl (by omega) (by unfold L; omega)
      unfold L at *
      unfold sevenCount
      split
      · omega
      · rename_i h7
        have := hseven h7
        omega
    · have h7 := third_join_nondividing hlo ha hh
      have := hseven h7
      have hclass := third_join_seven_bounds h7 hlo hu hA ha (by omega) (by omega)
      have := third_join_seven_upper hd h7 hlo hu (by omega) hA ha hclass
      rw [ite_eq_right h7]
      unfold sevenCount
      unfold L at *
      omega
  · obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider (n - N - 1) n (by omega)
    have hseven (h7 : ¬ 7 ∣ n) := third_join_seven_lower_high hd h7 hlo hu (by omega)
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    rcases hc _ inter_subset_right hav (by omega) with hi | hh
    · have hsub : (Ioc (n / 4) N \ A).card ≤ (Ioc (n / 4) N \ (A ∩ Icc 1 N)).card :=
        card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left)
      have := third_join_upper h6 (by omega) hN (by omega) hl hhi hA ha (by omega)
      unfold sevenCount
      split
      · omega
      · rename_i h7
        have := hseven h7
        omega
    · have h7 := third_join_nondividing hlo hav hh
      have := hseven h7
      have hclass := third_join_seven_bounds h7 hlo hu inter_subset_right hav
        (by omega) (by omega)
      have := third_join_seven_upper_high hd h7 hlo hu (by omega) hA ha hclass
      rw [ite_eq_right h7]
      unfold sevenCount
      omega

end Erdos361.Reciprocal
