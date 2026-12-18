module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced ranks at the fourth join

Subtract the linear cost that is constant on lists of a given rank sum.
If every list has nonnegative adjusted cost but the adjusted costs over
the ranks sum to at most zero, reflection produces a tight list of at
least the mean length.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Finset

private theorem rank_reflect (w : ℕ → ℝ) {L J M : ℕ} (hM : M = L + J) :
    ∑ i ∈ Icc L J, (w i + w (M - i)) = 2 * ∑ i ∈ Icc L J, w i := by
  rw [← Ico_add_one_right_eq_Icc, sum_add_distrib, two_mul,
    sum_Ico_reflect w L (show J + 1 ≤ M + 1 by omega),
    show M + 1 - (J + 1) = L by omega, show M + 1 - L = J + 1 by omega]

private theorem rank_pair (w : ℕ → ℝ) {L J M : ℕ} (hL : L ≤ J) (hM : M = L + J)
    (hs : ∑ i ∈ Icc L J, w i ≤ 0) :
    ∃ i ∈ Icc L J, w i + w (M - i) ≤ 0 := by
  by_contra! h
  have hpos := sum_pos (f := fun i => w i + w (M - i)) h (nonempty_Icc.mpr hL)
  rw [rank_reflect w hM] at hpos
  linarith only [hpos, hs]

set_option maxHeartbeats 800000 in
private theorem rank_balance {N J : ℕ} (w : ℕ → ℝ) (hJ : 0 < J) (hN : J ≤ N)
    (h : ∀ l : List ℕ, (∀ i ∈ l, 1 ≤ i ∧ i ≤ J) → l.sum = N → 0 ≤ (l.map w).sum)
    (hs : ∑ i ∈ Icc 1 J, w i ≤ 0) :
    (∑ i ∈ Icc 1 J, w i) = 0 ∧
    ∃ l : List ℕ, (∀ i ∈ l, 1 ≤ i ∧ i ≤ J) ∧ l.sum = N ∧
      2 * N ≤ l.length * (J + 1) ∧ (l.map w).sum = 0 := by
  have hpair (i : ℕ) (hi : 1 ≤ i ∧ i ≤ J) (hj : 1 ≤ N - i ∧ N - i ≤ J) :
      0 ≤ w i + w (N - i) := by
    simpa using h [i, N - i] (by simpa using And.intro hi hj)
      (by simp only [List.sum_cons, List.sum_nil, add_zero]; omega)
  by_cases hsmall : N ≤ 2 * J
  · by_cases heq : N = J
    · subst N
      have hw : 0 ≤ w J := by
        simpa using h [J] (by simpa using (show 1 ≤ J by omega)) (by simp)
      by_cases hone : J = 1
      · subst J
        simp at hs
        have h₁ := le_antisymm hs hw
        exact ⟨by simpa using h₁, [1], by simp, by simp, by decide, by simpa using h₁⟩
      have hsplit : ∑ i ∈ Icc 1 J, w i = ∑ i ∈ Icc 1 (J - 1), w i + w J := by
        simpa only [Nat.sub_add_cancel hJ] using sum_Icc_succ_top (f := w)
          (show 1 ≤ J - 1 + 1 by omega)
      have hp := rank_reflect w (show J = 1 + (J - 1) by omega)
      have hnn : 0 ≤ ∑ i ∈ Icc 1 (J - 1), (w i + w (J - i)) := by
        apply sum_nonneg
        intro i hi
        obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
        exact hpair i (by omega) (by omega)
      obtain ⟨i, hi, hcost⟩ := rank_pair w (show 1 ≤ J - 1 by omega)
        (show J = 1 + (J - 1) by omega) (by linarith only [hs, hsplit, hw])
      obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
      refine ⟨by linarith only [hs, hsplit, hp, hnn, hw], [i, J - i], ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> omega
      · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
      · change _ ≤ 2 * (J + 1)
        omega
      · simpa using le_antisymm hcost (hpair i (by omega) (by omega))
    let K := N - J - 1
    have hk : K < J := by unfold K; omega
    have hK : N = (K + 1) + J := by unfold K; omega
    have hsplit : ∑ i ∈ Icc 1 J, w i =
        ∑ i ∈ Icc 1 K, w i + ∑ i ∈ Icc (K + 1) J, w i := by
      simpa only [Ico_add_one_right_eq_Icc] using
        (sum_Ico_consecutive w (show 1 ≤ K + 1 by omega) (show K + 1 ≤ J + 1 by omega)).symm
    have hp := rank_reflect w hK
    have hnn : 0 ≤ ∑ i ∈ Icc (K + 1) J, (w i + w (N - i)) := by
      apply sum_nonneg
      intro i hi
      obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
      exact hpair i (by omega) (by omega)
    by_cases hzero : K = 0
    · rw [hzero, zero_add] at hK hp hnn
      obtain ⟨i, hi, hcost⟩ := rank_pair w hJ hK hs
      obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
      refine ⟨by linarith only [hs, hp, hnn], [i, N - i], ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> omega
      · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
      · change _ ≤ 2 * (J + 1)
        omega
      · simpa using le_antisymm hcost (hpair i (by omega) (by omega))
    obtain ⟨hsK, l, hl, hsum, hlen, ht⟩ := rank_balance w (show 0 < K by omega)
      (show K ≤ N by omega) (fun l hl => h l fun i hi => ⟨(hl i hi).1, (hl i hi).2.trans hk.le⟩)
      (by linarith only [hs, hsplit, hp, hnn])
    exact ⟨by linarith only [hs, hsplit, hp, hnn, hsK], l,
      fun i hi => ⟨(hl i hi).1, (hl i hi).2.trans hk.le⟩, hsum,
      hlen.trans (Nat.mul_le_mul_left _ (by omega)), ht⟩
  obtain ⟨i, hi, hcost⟩ := rank_pair w hJ (show J + 1 = 1 + J by omega) hs
  obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
  let j := J + 1 - i
  have hj : 1 ≤ j ∧ j ≤ J := by unfold j; omega
  have hsum (l : List ℕ) (hl : l.sum = N - (J + 1)) : (i :: j :: l).sum = N := by
    simp only [List.sum_cons]
    unfold j
    omega
  have hmem (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ J) :
      ∀ x ∈ i :: j :: l, 1 ≤ x ∧ x ≤ J := by
    simp only [List.mem_cons]
    rintro x (rfl | rfl | hx)
    · omega
    · exact hj
    · exact hl _ hx
  have h' (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ J) (ht : l.sum = N - (J + 1)) :
      0 ≤ (l.map w).sum := by
    have h₀ := h _ (hmem l hl) (hsum l ht)
    simp only [List.map_cons, List.sum_cons, j] at h₀
    linarith only [h₀, hcost]
  obtain ⟨hs', l, hl, ht, hlen, htight⟩ := rank_balance w hJ
    (show J ≤ N - (J + 1) by omega) h' hs
  refine ⟨hs', i :: j :: l, hmem l hl, hsum l ht, ?_, le_antisymm ?_ (h _ (hmem l hl) (hsum l ht))⟩
  · change 2 * N ≤ (l.length + 1 + 1) * (J + 1)
    rw [Nat.add_mul, Nat.add_mul]
    omega
  · simp only [List.map_cons, List.sum_cons, htight, add_zero, j]
    exact hcost
termination_by N + J
decreasing_by all_goals omega

private theorem rank_sum (J : ℕ) :
    (∑ i ∈ Icc 1 J, (i : ℝ)) = (J : ℝ) * (J + 1) / 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_Icc_succ_top (show 1 ≤ J + 1 by omega), ih, Nat.cast_add, Nat.cast_one]
    ring

/-- A lower bound for every list of ranks summing to the target forces a
triangular lower bound for the costs. At equality the bound is attained
by a list of length at least five when the mean length exceeds four. -/
theorem fourth_zero_conductor_ranks {N J : ℕ} {v : ℕ → ℝ} {H : ℝ} (hJ : 0 < J)
    (hN : J ≤ N)
    (h : ∀ l : List ℕ, (∀ i ∈ l, 1 ≤ i ∧ i ≤ J) → l.sum = N → H ≤ (l.map v).sum) :
    H * J * (J + 1) / (2 * N) ≤ ∑ i ∈ Icc 1 J, v i ∧
    ((∑ i ∈ Icc 1 J, v i) = H * J * (J + 1) / (2 * N) → 4 * (J + 1) < 2 * N →
      ∃ l : List ℕ, (∀ i ∈ l, 1 ≤ i ∧ i ≤ J) ∧ l.sum = N ∧
        5 ≤ l.length ∧ (l.map v).sum = H) := by
  let w (i : ℕ) := v i - H / N * i
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (hJ.trans_le hN)
  have hsum (l : List ℕ) : (l.map w).sum = (l.map v).sum - H / N * l.sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih, Nat.cast_add]
      unfold w
      ring
  have hword (l : List ℕ) (hl : ∀ i ∈ l, 1 ≤ i ∧ i ≤ J) (ht : l.sum = N) :
      0 ≤ (l.map w).sum := by
    rw [hsum, ht, div_mul_cancel₀ _ hpos.ne']
    exact sub_nonneg.mpr (h l hl ht)
  have htotal : (∑ i ∈ Icc 1 J, w i) =
      (∑ i ∈ Icc 1 J, v i) - H * J * (J + 1) / (2 * N) := by
    unfold w
    rw [sum_sub_distrib, ← mul_sum, rank_sum]
    rw [div_mul_div_comm, mul_comm (N : ℝ) 2, ← mul_assoc]
  by_cases hs : ∑ i ∈ Icc 1 J, w i ≤ 0
  · obtain ⟨heq, l, hl, ht, hlen, hc⟩ := rank_balance w hJ hN hword hs
    rw [hsum, ht, div_mul_cancel₀ _ hpos.ne'] at hc
    refine ⟨by linarith only [heq, htotal], fun _ h₅ => ⟨l, hl, ht, ?_, sub_eq_zero.mp hc⟩⟩
    exact (show 4 < l.length from lt_of_not_ge fun hle =>
      (not_le_of_gt h₅) (hlen.trans (Nat.mul_le_mul_right _ hle)))
  · exact ⟨by linarith only [hs, htotal], fun heq => False.elim (by linarith only [hs, htotal, heq])⟩

/-- The normalized cost form, indexed from zero as in the prime
conductor argument. The tight word has the same rank guarantee. -/
theorem fourth_zero_conductor_fin {N J : ℕ} {v : Fin J → ℝ} (hJ : 0 < J)
    (hN : J ≤ N) (h : ∀ (m : ℕ), 1 ≤ m → ∀ j : Fin m → Fin J,
      N ≤ ∑ i, ((j i).val + 1) → 1 ≤ ∑ i, v (j i)) :
    (J : ℝ) * (J + 1) / (2 * N) ≤ ∑ i, v i ∧
    ((∑ i, v i) = (J : ℝ) * (J + 1) / (2 * N) → 4 * (J + 1) < 2 * N →
      ∃ m : ℕ, ∃ j : Fin m → Fin J,
        N ≤ ∑ i, ((j i).val + 1) ∧ 5 ≤ m ∧ ∑ i, v (j i) = 1) := by
  let r (i : ℕ) : Fin J := ⟨min (i - 1) (J - 1), by omega⟩
  let w := v ∘ r
  have htotal : ∑ i ∈ Icc 1 J, w i = ∑ i, v i := by
    symm
    refine sum_bij (fun (i : Fin J) _ => i.val + 1) ?_ ?_ ?_ ?_
    · intro i _
      exact mem_Icc.mpr (by omega)
    · intro i _ j _ hij
      exact Fin.ext (by omega)
    · intro i hi
      obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
      exact ⟨⟨i - 1, by omega⟩, mem_univ _, Nat.sub_add_cancel hi₀⟩
    · intro i _
      change v i = v (r (i.val + 1))
      apply congrArg v
      apply Fin.ext
      change i.val = min (i.val + 1 - 1) (J - 1)
      omega
  have hrank (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ J) :
      ∑ i : Fin l.length, ((r (l.get i)).val + 1) = l.sum := by
    calc
      _ = ∑ i, l.get i := by
        apply sum_congr rfl
        intro i _
        obtain ⟨hi₀, hi₁⟩ := hl _ (List.get_mem l i)
        change min (l.get i - 1) (J - 1) + 1 = l.get i
        omega
      _ = _ := by rw [← List.sum_ofFn, List.ofFn_get]
  have hcost (l : List ℕ) : ∑ i, v (r (l.get i)) = (l.map w).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (w ∘ l.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  have hword (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ J) (ht : l.sum = N) :
      1 ≤ (l.map w).sum := by
    have hm : 1 ≤ l.length := by
      cases l with
      | nil => simp at ht; omega
      | cons i l => simp
    rw [← hcost]
    exact h _ hm (fun i => r (l.get i)) ((hrank l hl).trans ht).symm.le
  obtain ⟨hbound, htight⟩ := fourth_zero_conductor_ranks hJ hN hword
  rw [one_mul, htotal] at hbound htight
  refine ⟨hbound, fun heq hlen => ?_⟩
  obtain ⟨l, hl, ht, h₅, hc⟩ := htight heq hlen
  exact ⟨l.length, fun i => r (l.get i), ((hrank l hl).trans ht).symm.le, h₅,
    (hcost l).trans hc⟩

end Erdos361.Reciprocal
