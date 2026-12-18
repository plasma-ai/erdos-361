module

public import Erdos361.Exact.FinalTable
import Erdos361.Exact.FinalTransfer
import Erdos361.Exact.HalfMiddleTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stability above the last switch on multiples of 4620

Restrict a competitive set to the fixed cutoff 31/70. The sharp count
there bounds the number of holes in the discarded tail by one plus
the inverse triangular correction.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

private theorem ninths_correction {K n z : ℕ} (hn : 2 * K * (4 * K + 1) ≤ n)
    (hz : z ≤ n) : 2 * K * (triangularInverse z + 1) ≤ n := by
  let L := triangularInverse z
  rcases le_total L (4 * K) with h | h
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)).trans hn
  have ht : L * (L + 1) / 2 ≤ z := (triangularInverse_spec z).1
  have hm := Nat.mul_le_mul_right (L + 1) h
  change 2 * K * (L + 1) ≤ n
  rw [Nat.mul_assoc] at hm ⊢
  omega

/-- Each competitive set fills almost all of the first band or
almost all of the interval above one third. -/
theorem ninths_stable (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4620 ∣ n → ∀ N : ℕ, 31 * n / 70 ≤ N → 2 * N < n →
      ∀ A ⊆ Icc 1 N, Avoids A n → N - n / 3 ≤ A.card →
        K * (Ioc (n / 10) (n / 9) \ A).card ≤ n ∨ K * (Ioc (n / 3) N \ A).card ≤ n := by
  have hT : Tendsto (fun n : ℕ => ((31 * n / 70 : ℕ) : ℝ) / n) atTop (𝓝 (31 / 70)) := by
    simpa using final_ratio_limit (i := 31) (j := 70) (by decide)
  have hl : (3 : ℝ) / 7 < 31 / 70 := by norm_num
  have hu : (31 : ℝ) / 70 < 4 / 9 := by norm_num
  filter_upwards [final_stability_420 hl hu hT (2 * K), final_exact_420 hl hu,
    eventually_ge_atTop (2 * K * (4 * K + 1))] with n hstab hex hn
  intro hd N hTN _ A hA ha hs
  have h420 := (by decide : 420 ∣ 4620).trans hd
  have h11 := (by decide : 11 ∣ 4620).trans hd
  let T := 31 * n / 70
  let C := A ∩ Icc 1 T
  have hav : Avoids C n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have hsplit : A.card ≤ C.card + (Ioc T N ∩ A).card := by
    refine (card_le_card ?_).trans (card_union_le C (Ioc T N ∩ A))
    intro x hx
    obtain ⟨h1, hN⟩ := mem_Icc.mp (hA hx)
    rcases le_or_gt x T with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_Icc.mpr ⟨h1, h⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_Ioc.mpr ⟨h, hN⟩, hx⟩)
  have htail := card_sdiff_add_card_inter (Ioc T N) A
  rw [Nat.card_Ioc] at htail
  change T ≤ N at hTN
  have hcomp : FinalCompetitive (31 / 70) n C := by
    have hm : finalMass (31 / 70) n = 31 / 70 - 1 / 3 := by
      rw [finalMass, ite_eq_left h11, max_eq_right (by norm_num)]
    have hc : 23 * (n : ℝ) ≤ 210 * C.card := by
      exact_mod_cast (show 23 * n ≤ 210 * C.card by unfold T at *; omega)
    rw [FinalCompetitive, hm]
    linarith
  have hh := hstab h420 C inter_subset_right hav hcomp
  norm_num [FinalDense, h11] at hh
  rcases hh with h | h
  · left
    have hsub := card_le_card (sdiff_subset_sdiff (Subset.refl (Ioc (n / 10) (n / 9)))
      (show C ⊆ A from inter_subset_left))
    exact (Nat.mul_le_mul (show K ≤ 2 * K by omega) hsub).trans h
  · right
    have hfloor : ⌊(31 : ℝ) / 70 * n⌋₊ = T := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (31 * n) 70
    have he := congrArg Prod.fst (hex h420)
    change intervalMaximumSize ⌊(31 : ℝ) / 70 * n⌋₊ n = _ at he
    norm_num [finalSwitchCounts, h11, hfloor] at he
    have hmax : C.card ≤ intervalMaximumSize T n :=
      le_intervalMaximumSize inter_subset_right hav
    have hbound : (Ioc T N \ A).card ≤ triangularInverse (n - 2 * T) + 1 := by
      have : n / 3 ≤ T := by unfold T; omega
      omega
    have hsmall := (Nat.mul_le_mul_left (2 * K) hbound).trans
      (ninths_correction hn (Nat.sub_le _ _))
    have hholes := half_middle_holes A (n / 3) T N
    change (Ioc (n / 3) N \ A).card ≤ (Ioc (n / 3) T \ C).card + (Ioc T N \ A).card at hholes
    apply (Nat.mul_le_mul_left K hholes).trans
    change 2 * K * (Ioc (n / 3) T \ C).card ≤ n at h
    rw [Nat.mul_assoc] at h hsmall
    rw [Nat.mul_add]
    omega

end Erdos361.Reciprocal
