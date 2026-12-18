module

public import Erdos361.Certificates.A10.P7Ranks.Checker
public import Erdos361.UpperBound.General.Rank
import Erdos361.Certificates.Ranks.Sound
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness of the P7 rank certificate -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.A10.P7Ranks

/-- The scalar inequalities supplied by the ordered first occurrences of positive labels. -/
structure RankRows (e m : ℕ) (z : ℕ → ℝ) : Prop where
  /-- Each first occurrence is above the least-scale floor. -/
  floor : ∀ j ∈ Finset.Icc 1 m, 17 / 200 ≤ z j
  /-- A passing repetition costs at least the complementary tail budget. -/
  repeat_cost : ∀ j ∈ Finset.Icc 1 m, ∀ h : ℕ, 0 < h →
    (∀ d, d ∣ e → ¬ d ∣ 60 → halfSupportRank e d ≤ h * (j * d / e)) →
    49 / 80 ≤ h * z j
  /-- The two-copy test fails for any nonempty full rank, since its cost would be too low. -/
  double_fails : 0 < m → ¬ ∀ d, d ∣ e → ¬ d ∣ 60 → halfSupportRank e d ≤ 2 * (m * d / e)

/-- A passing literal test passes the corresponding quotient rank inequalities. -/
theorem singleOK_sound {e j h : ℕ} (he : 0 < e)
    (hpass : Ranks.singleOK (Ranks.quotients 60 e) e j h = true) :
    ∀ d, d ∣ e → ¬ d ∣ 60 → halfSupportRank e d ≤ h * (j * d / e) := by
  intro d hd hd60
  have hd0 := Nat.pos_of_dvd_of_pos hd he
  have hde := Nat.le_of_dvd he hd
  have hmem : d ∈ Ranks.quotients 60 e := by
    rw [Ranks.quotients, List.mem_filter]
    refine ⟨List.mem_range'.mpr ⟨d - 1, by omega, by omega⟩, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · exact Nat.beq_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hd)
    · cases hz : Nat.beq (Nat.mod 60 d) 0
      · rfl
      · exact (hd60 (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hz))).elim
  have hle := Nat.ble_eq.mp (List.all_eq_true.mp hpass d hmem)
  have div_eq (x y : ℕ) : x.div y = x / y := rfl
  simpa only [Ranks.threshold_eq, halfSupportRank, Ranks.projection, Nat.mul_eq, div_eq] using hle

private theorem credit_le {e m j : ℕ} {z : ℕ → ℝ} (he : 0 < e) (hRows : RankRows e m z)
    (hj : j ∈ Finset.Icc 1 m) :
    (49 / 80 : ℝ) * (Ranks.singleCredit (Ranks.quotients 60 e) e j).val ≤ z j := by
  unfold Ranks.singleCredit
  let h := Ranks.repeats (Ranks.quotients 60 e) e j
  change (49 / 80 : ℝ) * (cond (Nat.blt 0 h && Ranks.singleOK (Ranks.quotients 60 e) e j h)
    (NQ.ofFrac 1 h) (NQ.ofNat 0)).val ≤ z j
  cases hc : Nat.blt 0 h && Ranks.singleOK (Ranks.quotients 60 e) e j h with
  | false =>
    simp only [Bool.cond_false, NQ.val_ofNat, Nat.cast_zero, Rat.cast_zero, mul_zero]
    linarith [hRows.floor j hj]
  | true =>
    obtain ⟨hh, hh'⟩ := Bool.and_eq_true_iff.mp hc
    have hh0 := Nat.blt_eq.mp hh
    have hm := hRows.repeat_cost j hj h hh0 (singleOK_sound he hh')
    rw [Bool.cond_true, NQ.val_ofFrac 1 hh0]
    push_cast
    rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hh0), mul_comm]
    exact hm

private theorem rankWidth_le {e m j : ℕ} {z : ℕ → ℝ} (he : 0 < e) (hRows : RankRows e m z)
    (hj : j ∈ Finset.Icc 1 m) : (3 / 10 : ℝ) - z j ≤ (rankWidth e j).val := by
  have hfee := credit_le he hRows hj
  let v : ℝ := (Ranks.singleCredit (Ranks.quotients 60 e) e j).val
  have hw : (3 / 10 : ℝ) - z j ≤
      max (3 / 10 - max (17 / 200) (49 / 80 * v)) 0 :=
    le_max_of_le_left (sub_le_sub_left (max_le (hRows.floor j hj) hfee) _)
  unfold rankWidth
  rw [NQ.val_tsub, Rat.cast_max, Rat.cast_sub, NQ.val_max, Rat.cast_max, NQ.val_mul, Rat.cast_mul]
  norm_num [cutoff, minimum, budget, NQ.val_ofFrac]
  dsimp only [v] at hw
  linarith

private theorem widths_val (e m : ℕ) :
    (widths e m).val = ∑ j ∈ Finset.Icc 1 m, (rankWidth e j).val := by
  induction m with
  | zero => simp [widths, NQ.val_ofNat]
  | succ m ih =>
    rw [widths, NQ.val_add, ih, Finset.sum_Icc_succ_top (Nat.succ_pos m)]

/-- The checked maximal support rank and all its widths give a mass upper bound. -/
theorem orderOK_sound {e m M : ℕ} {z : ℕ → ℝ} (he : 0 < e) (hRows : RankRows e m z)
    (hOK : orderOK e M = true) :
    (3 / 10 : ℝ) - 17 / 200 + (∑ j ∈ Finset.Icc 1 m, (3 / 10 - z j)) ≤ e * (293 / 5400) := by
  obtain ⟨hpass, hwidth⟩ := Bool.and_eq_true_iff.mp hOK
  have hm : m ≤ M := by
    by_contra! h
    apply hRows.double_fails (by omega)
    intro d hd hd60
    have hr := singleOK_sound he hpass d hd hd60
    have hmon : (M + 1) * d / e ≤ m * d / e :=
      Nat.div_le_div_right (Nat.mul_le_mul_right d (by omega))
    exact hr.trans (Nat.mul_le_mul_left 2 hmon)
  have hwidthR : ((cutoff.tsub minimum).add (widths e M)).val ≤ (cap.nsmul e).val :=
    (NQ.le_iff _ _).mp hwidth
  have hw : (∑ j ∈ Finset.Icc 1 m, ((3 / 10 : ℝ) - z j)) ≤ (widths e M).val := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 m, ((rankWidth e j).val : ℝ) :=
        Finset.sum_le_sum fun j hj => rankWidth_le he hRows hj
      _ ≤ ∑ j ∈ Finset.Icc 1 M, ((rankWidth e j).val : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hm)
        exact fun j _ _ => Rat.cast_nonneg.mpr (NQ.val_nonneg (rankWidth e j))
      _ = _ := by exact_mod_cast (widths_val e M).symm
  have hbound : (((cutoff.tsub minimum).add (widths e M)).val : ℝ) ≤ (cap.nsmul e).val :=
    Rat.cast_le.mpr hwidthR
  rw [NQ.val_add, Rat.cast_add, NQ.val_tsub, NQ.val_nsmul] at hbound
  norm_num [cutoff, minimum, cap, NQ.val_ofFrac] at hbound
  linarith

end Erdos361.Certificates.A10.P7Ranks
