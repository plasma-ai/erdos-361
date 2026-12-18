module

public import Erdos361.UpperBound.General.OriginalRankReceiver
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strictness of a finite rank bound below its tail ceiling

A smaller tail height saves mass in every paired rank and in
every unpaired rank charging more than the floor. If neither
occurs at equality, one more rank fits with positive width.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A repeat test at the full order needs at least two summands. -/
private theorem eighth_join_rank_room {e j k : ℕ} {lo C : ℝ}
    (he : 17 ≤ e) (heD : ¬ e ∣ 4620) (hj : j ≤ (e - 1) / 2)
    (hl : lo < 1 / 20) (hc : 2 / 5 ≤ C) (hr : 0 < k → ClassRepeatRankOK 4620 e j k) :
    max lo ((1 - C) / (k : ℝ)) < 23 / 60 := by
  refine max_lt (by linarith) ?_
  by_cases hk : k = 0
  · norm_num [hk]
  have hk' : 2 ≤ k := by
    by_contra! h
    obtain rfl : k = 1 := by omega
    have hr' := hr (by decide) e
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, dvd_refl e, heD⟩)
    rw [halfSupportRank, ite_eq_left rfl, one_mul, Nat.mul_div_cancel _ (by omega : 0 < e)] at hr'
    omega
  have hk'' : (2 : ℝ) ≤ k := by exact_mod_cast hk'
  exact (div_lt_iff₀ (by linarith : (0 : ℝ) < k)).mpr (by linarith)

/-- At a strictly lower height, the original non-strict rank
comparison excludes equality without a new certificate. -/
theorem eighth_join_rank_strict {e Q : ℕ} {lo C c : ℝ} {arity : ℕ → ℕ}
    (he : 17 ≤ e) (heD : ¬ e ∣ 4620) (hodd : Odd e)
    (hl₀ : 0 ≤ lo) (hl : lo < 1 / 20) (hc : 2 / 5 ≤ C) (hc' : C ≤ 37 / 80) (hlt : c < C)
    (hq : (e - 1) / 2 + 1 ≤ Q)
    (hr : ∀ j ∈ Finset.Icc 1 ((e - 1) / 2), 0 < arity j → ClassRepeatRankOK 4620 e j (arity j))
    (hnum : ∀ ν ≤ (e - 1) / 2, boundedRankReceiverEnvelope (23 / 60) lo C e ν Q arity ≤ 1 / 12)
    (ν : ℕ) (hν : ν ≤ (e - 1) / 2) :
    boundedRankReceiverEnvelope (23 / 60) lo c e ν Q arity < 1 / 12 := by
  let f (x : ℝ) (j : ℕ) := 23 / 60 - max lo ((1 - x) / (arity j : ℝ))
  have hmono (j : ℕ) : f c j ≤ f C j :=
    sub_le_sub_left (max_le_max le_rfl
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) _
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  have hbase : lo ≤ (1 - C) / 2 := by linarith
  have hbase' : lo ≤ (1 - c) / 2 := by linarith
  have hν' := hnum ν hν
  unfold boundedRankReceiverEnvelope at hν' ⊢
  rw [div_lt_iff₀ he', max_eq_right hbase']
  rw [div_le_iff₀ he', max_eq_right hbase] at hν'
  have hsum := Finset.sum_le_sum (s := Finset.Icc 1 (unpairedRankCount ν Q)) fun j _ => hmono j
  rcases (show unpairedRankCount ν Q ≤ ν from min_le_left _ _).lt_or_eq with hm | hm
  · have hp : (0 : ℝ) < ((ν - unpairedRankCount ν Q : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm)
    exact lt_of_lt_of_le (add_lt_add_of_le_of_lt (add_le_add le_rfl hsum)
      (mul_lt_mul_of_pos_left (by linarith) hp)) hν'
  rw [hm, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at hν' ⊢
  rw [hm] at hsum
  by_cases hx : ∃ j ∈ Finset.Icc 1 ν, lo < (1 - C) / (arity j : ℝ)
  · obtain ⟨j, hj, hj'⟩ := hx
    have hk : (0 : ℝ) < arity j := by
      by_contra! h
      rw [le_antisymm h (Nat.cast_nonneg _), div_zero] at hj'
      exact hl₀.not_gt hj'
    have hlt' : f c j < f C j := by
      unfold f
      rw [max_eq_right hj'.le]
      exact sub_lt_sub_left (lt_of_lt_of_le (div_lt_div_of_pos_right
        (sub_lt_sub_left hlt 1) hk) (le_max_right _ _)) _
    exact lt_of_lt_of_le (add_lt_add_right (Finset.sum_lt_sum (fun i _ => hmono i)
      ⟨j, hj, hlt'⟩) _) hν'
  push Not at hx
  have hall : (∑ j ∈ Finset.Icc 1 ν, f C j) = ν * (23 / 60 - lo) := by
    have hcost (j : ℕ) (hj : j ∈ Finset.Icc 1 ν) : f C j = 23 / 60 - lo := by
      simp only [f, max_eq_left (hx j hj)]
    rw [Finset.sum_congr rfl hcost, Finset.sum_const,
      nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hshort : 4 * (ν + 1) < e := by
    change 23 / 60 - lo + ∑ j ∈ Finset.Icc 1 ν, f C j ≤ _ at hν'
    rw [hall] at hν'
    have hw := mul_lt_mul_of_pos_left (show (1 : ℝ) / 3 < 23 / 60 - lo by linarith)
      (by positivity : (0 : ℝ) < ν + 1)
    exact_mod_cast (show (4 : ℝ) * (ν + 1) < e by linarith)
  obtain ⟨_, hodd⟩ := hodd
  have hn : ν + 1 ≤ (e - 1) / 2 := by omega
  have heq : unpairedRankCount (ν + 1) Q = ν + 1 := min_eq_left (by omega)
  have hpos : 0 < f C (ν + 1) := sub_pos.mpr (eighth_join_rank_room he heD hn hl hc
    (hr _ (Finset.mem_Icc.mpr ⟨by omega, hn⟩)))
  have hnext := hnum (ν + 1) hn
  unfold boundedRankReceiverEnvelope at hnext
  rw [div_le_iff₀ he', heq, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ ν + 1)] at hnext
  exact lt_of_lt_of_le (add_lt_add_right (lt_of_le_of_lt hsum (lt_add_of_pos_right _ hpos)) _) hnext

end Erdos361.Reciprocal
