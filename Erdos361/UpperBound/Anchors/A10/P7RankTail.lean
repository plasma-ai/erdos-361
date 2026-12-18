module

public import Erdos361.Certificates.A10.P7Ranks.Sound
import Erdos361.UpperBound.General.RankBreakpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Large-order repeat ranks for the P7 anchor -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.A10

open Certificates.A10.P7Ranks (RankRows)

private theorem repeatFour {e d j : ℕ} (he : 71 ≤ e) (hodd : Odd e) (hd : d ∣ e)
    (hd60 : ¬ d ∣ 60) (hj : (2 / 11 : ℝ) ≤ (j : ℝ) / e) :
    halfSupportRank e d ≤ 4 * (j * d / e) := by
  have hj' : (2 / 11 : ℚ) ≤ (j : ℚ) / e := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hj
  have hd0 := Nat.pos_of_dvd_of_pos hd (show 0 < e by omega)
  have hd1 : d ≠ 1 := by rintro rfl; exact hd60 (one_dvd 60)
  exact halfSupportRank_le_repeat_of_classBreakpoint (n := 60) dvd_rfl (by decide : 0 < 71)
    (by decide : 71 ≤ 71) he hodd (by omega) hd hd60
    (by decide) (by unfold ProperRankBreakpointsOK; decide +kernel) (by norm_num) hj'

private theorem repeatThree {e d j : ℕ} (he : 71 ≤ e) (hodd : Odd e) (hd : d ∣ e)
    (hd60 : ¬ d ∣ 60) (hj : (2 / 9 : ℝ) ≤ (j : ℝ) / e) :
    halfSupportRank e d ≤ 3 * (j * d / e) := by
  have hj' : (2 / 9 : ℚ) ≤ (j : ℚ) / e := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hj
  have hd0 := Nat.pos_of_dvd_of_pos hd (show 0 < e by omega)
  have hd1 : d ≠ 1 := by rintro rfl; exact hd60 (one_dvd 60)
  exact halfSupportRank_le_repeat_of_classBreakpoint (n := 60) dvd_rfl (by decide : 0 < 71)
    (by decide : 71 ≤ 71) he hodd (by omega) hd hd60
    (by decide) (by unfold ProperRankBreakpointsOK; decide +kernel) (by norm_num) hj'

private theorem early_count {e m : ℕ} (he : 0 < e) {x : ℝ} (hx : 0 ≤ x) :
    (((Finset.Icc 1 m).filter (fun j : ℕ => (j : ℝ) / e < x)).card : ℝ) ≤ x * e := by
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hsub : (Finset.Icc 1 m).filter (fun j : ℕ => (j : ℝ) / e < x) ⊆ Finset.Icc 1 ⌊x * e⌋₊ := by
    intro j hj
    obtain ⟨hjI, hjx⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjI).1, Nat.le_floor ((div_lt_iff₀ heR).mp hjx).le⟩
  have hc := Finset.card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (mul_nonneg hx heR.le))

/-- The right rectangles below the decreasing three-step width envelope give the P7
large-index cap, with the remaining single zero-class width charged at order 71. -/
theorem p7_rank_large {e m : ℕ} {z : ℕ → ℝ} (he : 71 ≤ e) (hodd : Odd e)
    (hm : (m : ℝ) / e ≤ 2 / 7) (hr : RankRows e m z) :
    (3 / 10 : ℝ) - 17 / 200 + (∑ j ∈ Finset.Icc 1 m, (3 / 10 - z j)) ≤
      e * (3196507 / 59043600) := by
  classical
  let w₀ : ℝ := 3 / 10 - 17 / 200
  let w₄ : ℝ := 3 / 10 - 49 / 320
  let w₃ : ℝ := 3 / 10 - 49 / 240
  let I := Finset.Icc 1 m
  have he0 : 0 < e := by omega
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he0
  have hmass : (m : ℝ) ≤ 2 / 7 * e := (div_le_iff₀ heR).mp hm
  have hlow : (((I.filter fun j : ℕ => (j : ℝ) / e < 2 / 11).card : ℕ) : ℝ) ≤ 2 / 11 * e :=
    early_count he0 (by norm_num)
  have hmid : (((I.filter fun j : ℕ => (j : ℝ) / e < 2 / 9).card : ℕ) : ℝ) ≤ 2 / 9 * e :=
    early_count he0 (by norm_num)
  have hpoint : ∀ j ∈ I, 3 / 10 - z j ≤ w₃ +
      (if (j : ℝ) / e < 2 / 11 then w₀ - w₄ else 0) +
      (if (j : ℝ) / e < 2 / 9 then w₄ - w₃ else 0) := by
    intro j hj
    by_cases hj₀ : (j : ℝ) / e < 2 / 11
    · have hj₁ : (j : ℝ) / e < 2 / 9 := hj₀.trans (by norm_num)
      simp only [ite_eq_left hj₀, ite_eq_left hj₁]
      dsimp [w₀, w₄, w₃]
      linarith [hr.floor j hj]
    · by_cases hj₁ : (j : ℝ) / e < 2 / 9
      · have h4 := hr.repeat_cost j hj 4 (by decide) fun d hd hd60 =>
          repeatFour he hodd hd hd60 (le_of_not_gt hj₀)
        simp only [ite_eq_right hj₀, ite_eq_left hj₁]
        dsimp [w₄, w₃]
        norm_num at h4
        linarith
      · have h3 := hr.repeat_cost j hj 3 (by decide) fun d hd hd60 =>
          repeatThree he hodd hd hd60 (le_of_not_gt hj₁)
        simp only [ite_eq_right hj₀, ite_eq_right hj₁, add_zero]
        dsimp [w₃]
        norm_num at h3
        linarith
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hI : I.card = m := by simp [I, Nat.card_Icc]
  rw [hI] at hsum
  have hA := mul_le_mul_of_nonneg_right hmass (show 0 ≤ w₃ by norm_num [w₃])
  have hB := mul_le_mul_of_nonneg_right hlow (show 0 ≤ w₀-w₄ by norm_num [w₀, w₄])
  have hC := mul_le_mul_of_nonneg_right hmid (show 0 ≤ w₄-w₃ by norm_num [w₄, w₃])
  have hfloor : (71 : ℝ) ≤ e := by exact_mod_cast he
  dsimp [I, w₀, w₄, w₃] at hsum hA hB hC ⊢
  linarith

end Erdos361.A10
