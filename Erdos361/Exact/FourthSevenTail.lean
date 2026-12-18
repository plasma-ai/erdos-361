module

public import Erdos361.Exact.SevenJoinTransfer
import Erdos361.Exact.HalfMiddleTail
import Erdos361.Exact.BandHigh
import Erdos361.UpperBound.Rows.Row15.Main
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The interval beyond the order-seven transition

Apply the two alternatives at the lower floor of 37n/150. The extra
sites must be almost full. This excludes dense multiples of seven
and leaves enough room for the holes in the longer interval.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

private theorem fourth_seven_transfer {A : Finset ℕ} {T N n : ℕ}
    (hl : 20 * n ≤ 100 * T) (ht : T ≤ N) (hu : 4 * N ≤ n)
    (hbound : 625 * (intervalMaximumSize T n + n / 5 + 1) ≤ N + 624 * T)
    (hc : ∀ C ⊆ Icc 1 T, Avoids C n → T - n / 5 ≤ C.card → SevenJoinDense T n C)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n) (hsize : N - n / 5 ≤ A.card) :
    3125 * ((Ioc (n / 5) N \ A).card + 1) + n / 5 + (n - 4 * N) ≤ N := by
  let C := A ∩ Icc 1 T
  have hav : Avoids C n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have hmax : C.card ≤ intervalMaximumSize T n :=
    le_intervalMaximumSize inter_subset_right hav
  have hsplit : A.card ≤ C.card + (Ioc T N ∩ A).card := by
    refine (card_le_card ?_).trans (card_union_le C (Ioc T N ∩ A))
    intro x hx
    obtain ⟨h1, hn⟩ := mem_Icc.mp (hA hx)
    rcases le_or_gt x T with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_Icc.mpr ⟨h1, h⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_Ioc.mpr ⟨h, hn⟩, hx⟩)
  have htail := card_sdiff_add_card_inter (Ioc T N) A
  rw [Nat.card_Ioc] at htail
  rcases hc C inter_subset_right hav (by omega) with hd | hd
  · have hholes : (Ioc (n / 5) N \ A).card ≤
        (Ioc (n / 5) T \ C).card + (Ioc T N \ A).card :=
      half_middle_holes A (n / 5) T N
    omega
  · exact (half_middle_exclude hl ht (by omega) ha (by omega) hd).elim

private theorem fourth_seven_room {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n → ∀ N : ℕ, (37 / 150 + δ) * n < (N : ℝ) →
      let T := 37 * n / 150
      T ≤ N ∧ 625 * (intervalMaximumSize T n + n / 5 + 1) ≤ N + 624 * T := by
  have hrow := row15_holds (37 / 150) (by norm_num) (by norm_num)
  norm_num at hrow
  obtain ⟨K, hK⟩ := hrow (δ / 1250) (by positivity)
  have hsmall := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 2500
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0,
    hsmall.eventually (gt_mem_nhds hδ)] with n hk hn he
  intro h60 N hN
  let T := 37 * n / 150
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hT : ⌊(37 : ℝ) / 150 * n⌋₊ = T := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (37 * n) 150
  have hb := (div_le_iff₀ hn').mp (hK n hk h60)
  change (intervalMaximumSize ⌊(37 : ℝ) / 150 * n⌋₊ n : ℝ) ≤ _ at hb
  rw [hT] at hb
  rw [div_lt_iff₀ hn'] at he
  have ht : 150 * (T : ℝ) ≤ 37 * n := by
    exact_mod_cast (show 150 * T ≤ 37 * n by unfold T; omega)
  have ht' : 37 * (n : ℝ) < 150 * T + 150 := by
    exact_mod_cast (show 37 * n < 150 * T + 150 by unfold T; omega)
  have h5 : 5 * ((n / 5 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (show 5 * (n / 5) ≤ n by omega)
  constructor
  · exact_mod_cast (show (T : ℝ) ≤ N by linarith)
  · exact_mod_cast (show 625 * ((intervalMaximumSize T n : ℝ) + ((n / 5 : ℕ) : ℝ) + 1) ≤
      N + 624 * (T : ℝ) by linarith)

/-- Outside any fixed positive neighborhood to the right of 37/150
the interval gives both values uniformly, including N = n/4. -/
theorem fourth_seven_tail {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n → ∀ N : ℕ, (37 / 150 + δ) * n < (N : ℝ) → 4 * N ≤ n →
      intervalMaximumSize N n = N - n / 5 + 2 + triangularInverse (n - 4 * N + 5) ∧
      intervalMaximumSize (n - N - 1) n = n / 2 - n / 5 + 1 := by
  have hT : Tendsto (fun n : ℕ => ((37 * n / 150 : ℕ) : ℝ) / n) atTop (𝓝 (37 / 150)) := by
    apply Shared.tendsto_div_of_abs_sub_le le_rfl
    refine Eventually.of_forall fun n => ?_
    have h := Shared.abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 37 / 150) n
    have he : ⌊(37 : ℝ) / 150 * n⌋₊ = 37 * n / 150 := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (37 * n) 150
    rwa [he] at h
  filter_upwards [fourth_seven_room hδ, seven_join_stability hT, eventually_ge_atTop 1000000]
    with n hroom hclose hn
  intro h60 N hN hu
  obtain ⟨ht, hb⟩ := hroom h60 N hN
  have h5 : n = (4 + 1) * (n / 5) := by omega
  have hs : ∀ A ⊆ Icc 1 N, Avoids A n → N - n / 5 ≤ A.card →
      (4 + 1) ^ 5 * ((Ioc (n / 5) N \ A).card + 1) + n / 5 + (n - 4 * N) ≤ N :=
    fun _ => fourth_seven_transfer (by omega) ht hu hb (hclose h60)
  let L := triangularInverse (n - 4 * N + 5)
  obtain ⟨hl, hh⟩ := triangularInverse_spec (n - 4 * N + 5)
  have htri : L * (L + 1) / 2 < n - 4 * N + (4 - 1) * 4 / 2 := by unfold L; omega
  obtain ⟨hk, hv, hL⟩ := band_fits (by decide : 2 ≤ 4) h5 hu (by omega) htri
  exact ⟨band_eq_of_stability (by decide : 2 ≤ 4) h5 hk hv hu hL htri (by omega) hs,
    band_high_eq_of_stability (by decide : 3 ≤ 4) h5 (by omega) (by omega) hu hs⟩

end Erdos361.Reciprocal
