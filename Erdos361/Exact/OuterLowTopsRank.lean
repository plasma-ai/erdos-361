module

public import Erdos361.Exact.FifthProfileTopsRank
public import Erdos361.UpperBound.Outer.Bands.ScalarRows
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating the ranks of a full zero class at the four low joins -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Mass thresholds for successive arities starting at `k`. -/
private noncomputable def outerLayer (k i : ℕ) : ℝ :=
  if i = 0 then 0 else if i = 39 then bandJoin k else bandJoin k - 1 / ((k : ℝ) + i)

/-- Upper bounds on the layer widths in millionths. -/
private def outerWeight (k i : ℕ) : ℕ :=
  if i = 0 then 1000000 / ((k + 1) * (k + 2)) + 1
  else if i = 38 then 1000000 / (k + 38) + 1
  else 1000000 / ((k + i) * (k + i + 1)) + 1

private def outerCharge (k e : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => outerCharge k e i + outerWeight k i * fifthRankCap e (k + i)

set_option maxHeartbeats 8000000 in
private theorem outer_charge_lt :
    ∀ k ∈ List.range 10, 6 ≤ k → ∀ e ∈ List.range 44, 17 ≤ e → ¬ (k = 9 ∧ e = 17) →
      (k + 1) * (k + 2) * outerCharge k e 39 < 1000000 * e := by
  decide +kernel

private theorem outer_weight_bound {d : ℕ} (hd : 0 < d) :
    1 / (d : ℝ) ≤ (↑(1000000 / d + 1 : ℕ) : ℝ) / 1000000 := by
  have h : 1000000 ≤ (1000000 / d + 1) * d := by
    rw [Nat.add_mul, one_mul]
    exact (Nat.lt_div_mul_add (a := 1000000) hd).le
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact_mod_cast h

private theorem outer_layer_step {k i : ℕ} (hi : i < 39) :
    outerLayer k (i + 1) - outerLayer k i ≤ (outerWeight k i : ℝ) / 1000000 := by
  by_cases hz : i = 0
  · subst i
    have hw := outer_weight_bound (d := (k + 1) * (k + 2)) (by positivity)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hw
    have heq : bandJoin k - 1 / ((k : ℝ) + 1) = bandBaseline k := by
      unfold bandJoin bandBaseline
      field_simp
      ring
    change bandJoin k - 1 / ((k : ℝ) + (↑(1 : ℕ) : ℝ)) - 0 ≤ _
    rw [Nat.cast_one, sub_zero, heq]
    exact hw
  by_cases he : i = 38
  · subst i
    have hw := outer_weight_bound (d := k + 38) (by positivity)
    simpa [outerLayer, outerWeight] using hw
  have hi' : 0 < i := by omega
  have hw := outer_weight_bound (d := (k + i) * (k + i + 1)) (by positivity)
  simp only [outerLayer, outerWeight, ite_eq_right (show i + 1 ≠ 0 by omega),
    ite_eq_right (show i + 1 ≠ 39 by omega), ite_eq_right hz, ite_eq_right he,
    ite_eq_right (show i ≠ 39 by omega)]
  have hden : (↑((k + i) * (k + i + 1) : ℕ) : ℝ) =
      ((k : ℝ) + i) * ((k : ℝ) + i + 1) := by push_cast; rfl
  rw [hden] at hw
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc (k : ℝ) (i : ℝ) 1]
  rw [show (bandJoin k - 1 / ((k : ℝ) + i + 1)) - (bandJoin k - 1 / ((k : ℝ) + i)) =
    1 / (((k : ℝ) + i) * ((k : ℝ) + i + 1)) by field_simp; ring]
  exact hw

/-- The projected ranks force a strict deficit from the baseline. -/
theorem outer_low_tops_rank {k e : ℕ} [NeZero e] (hk : 6 ≤ k) (hk' : k ≤ 9)
    (hl : 17 ≤ e) (hu : e < 44) (he : ¬ (k = 9 ∧ e = 17))
    (μ : ZMod e → ℝ) (hμ : ∀ r, 0 ≤ μ r) (hcap : ∀ r, μ r ≤ bandJoin k)
    (hrank : ∀ h : ℕ, k ≤ h →
      (univ.filter fun r => max 0 (bandJoin k - 1 / (h : ℝ)) < μ r).card ≤ fifthRankCap e h) :
    ∑ r, μ r < e * bandBaseline k := by
  have hsum (i : ℕ) (hi : i ≤ 39) :
      ∑ r, min (μ r) (outerLayer k i) ≤ (outerCharge k e i : ℝ) / 1000000 := by
    induction i with
    | zero => simp [outerLayer, outerCharge, fun r => min_eq_right (hμ r)]
    | succ i ih =>
      have hi₀ : i < 39 := by omega
      let A := univ.filter fun r => outerLayer k i < μ r
      have hlevel : outerLayer k i = max 0 (bandJoin k - 1 / ((k + i : ℕ) : ℝ)) := by
        by_cases hz : i = 0
        · subst i
          rw [outerLayer, ite_eq_left rfl, Nat.add_zero]
          exact (max_eq_left (sub_nonpos.mpr (bandJoin_mem (by omega : 1 ≤ k)).2)).symm
        rw [outerLayer, ite_eq_right hz, ite_eq_right (show i ≠ 39 by omega)]
        push_cast
        symm
        apply max_eq_right
        have hi' : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
        rw [sub_nonneg]
        exact (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < k + 1)
          (by linarith only [hi'])).trans (bandJoin_mem (by omega : 1 ≤ k)).1
      have hc : A.card ≤ fifthRankCap e (k + i) := by
        unfold A
        rw [hlevel]
        exact hrank _ (by omega)
      have hinc : (∑ r, min (μ r) (outerLayer k (i + 1))) - (∑ r, min (μ r) (outerLayer k i)) ≤
          (A.card : ℝ) * ((outerWeight k i : ℝ) / 1000000) := by
        rw [← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ r, if outerLayer k i < μ r then (outerWeight k i : ℝ) / 1000000 else 0 := by
            apply Finset.sum_le_sum
            intro r _
            split
            · rename_i hr
              rw [min_eq_right hr.le]
              exact (sub_le_sub_right (min_le_right _ _) _).trans (outer_layer_step hi₀)
            · rename_i hr
              rw [min_eq_left (le_of_not_gt hr)]
              exact sub_nonpos.mpr (min_le_left _ _)
          _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hm := mul_le_mul_of_nonneg_right (show (A.card : ℝ) ≤ fifthRankCap e (k + i)
        by exact_mod_cast hc) (show 0 ≤ (outerWeight k i : ℝ) / 1000000 by positivity)
      rw [outerCharge]
      push_cast
      linarith only [ih (by omega), hinc.trans hm]
  have h := hsum 39 le_rfl
  have hlast (r : ZMod e) : min (μ r) (outerLayer k 39) = μ r := by
    exact min_eq_left (by simpa [outerLayer] using hcap r)
  simp only [hlast] at h
  have hlt : ((k : ℝ) + 1) * (k + 2) * outerCharge k e 39 < 1000000 * (e : ℝ) := by
    exact_mod_cast outer_charge_lt k (List.mem_range.mpr (by omega)) hk e
      (List.mem_range.mpr hu) hl he
  refine h.trans_lt ?_
  rw [bandBaseline, ← mul_div_assoc, mul_one, div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith only [hlt]

end Erdos361.Reciprocal
