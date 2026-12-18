module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating the rank bounds for a full zero class at the fifth join -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The full quotient gives the first term. A sparse proper quotient
with a single label gives the second. -/
def fifthRankCap (e h : ℕ) : ℕ :=
  max ((e - 2) / h + 1) (e / 16)

/-- Upper endpoints for the mass layers, starting with arity five. -/
private noncomputable def layer (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i = 70 then 4 / 21 else 4 / 21 - 1 / (5 + (i : ℝ))

/-- Round each increment up to a whole millionth. -/
private def weight (i : ℕ) : ℕ :=
  if i = 0 then 23810 else if i = 69 then 13514 else 1000000 / ((5 + i) * (6 + i)) + 1

private def charge (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => charge e i + weight i * fifthRankCap e (5 + i)

set_option maxHeartbeats 8000000 in
private theorem charge_lt :
    ∀ e ∈ List.range 75, 16 ≤ e → e ≠ 17 → 42 * charge e 70 < 1000000 * e := by
  decide +kernel

private theorem layer_step {i : ℕ} (hi : i < 70) :
    layer (i + 1) - layer i ≤ (weight i : ℝ) / 1000000 := by
  by_cases hz : i = 0
  · subst i
    norm_num [layer, weight]
  by_cases he : i = 69
  · subst i
    norm_num [layer, weight]
  have h := Nat.lt_div_mul_add (a := 1000000)
    (show 0 < (5 + i) * (6 + i) by positivity)
  have hw : 1000000 ≤ weight i * ((5 + i) * (6 + i)) := by
    rw [weight, ite_eq_right hz, ite_eq_right he, Nat.add_mul, one_mul]
    exact h.le
  have hw' : (1000000 : ℝ) ≤ weight i * ((5 + (i : ℝ)) * (6 + i)) := by exact_mod_cast hw
  simp only [layer, ite_eq_right (show i + 1 ≠ 0 by omega), ite_eq_right (show i + 1 ≠ 70 by omega),
    ite_eq_right hz, ite_eq_right (show i ≠ 70 by omega), Nat.cast_add, Nat.cast_one]
  rw [show (5 : ℝ) + (i + 1 : ℝ) = 6 + i by ring]
  rw [show (4 / 21 - 1 / (6 + (i : ℝ))) - (4 / 21 - 1 / (5 + i)) =
    1 / ((5 + (i : ℝ)) * (6 + i)) by field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact hw'

/-- A bound on the number of labels of mass above each layer bounds
the total mass, including labels exactly at a threshold. -/
theorem fifth_profile_tops_rank {e : ℕ} [NeZero e] (hl : 16 ≤ e) (hu : e ≤ 74)
    (he : e ≠ 17) (μ : ZMod e → ℝ) (hμ : ∀ r, 0 ≤ μ r) (hcap : ∀ r, μ r ≤ 4 / 21)
    (hrank : ∀ h : ℕ, 5 ≤ h → h ≤ 74 →
      (univ.filter fun r => max 0 (4 / 21 - 1 / (h : ℝ)) < μ r).card ≤ fifthRankCap e h) :
    ∑ r, μ r < e * (1 / 42) := by
  have hsum (i : ℕ) (hi : i ≤ 70) :
      ∑ r, min (μ r) (layer i) ≤ (charge e i : ℝ) / 1000000 := by
    induction i with
    | zero => simp [layer, charge, fun r => min_eq_right (hμ r)]
    | succ i ih =>
      have hi₀ : i < 70 := by omega
      let A := univ.filter fun r => layer i < μ r
      have hlevel : layer i = max 0 (4 / 21 - 1 / ((5 + i : ℕ) : ℝ)) := by
        by_cases hz : i = 0
        · subst i
          norm_num [layer]
        rw [layer, ite_eq_right hz, ite_eq_right (show i ≠ 70 by omega)]
        push_cast
        symm
        apply max_eq_right
        have hi' : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hi']
      have hc : A.card ≤ fifthRankCap e (5 + i) := by
        unfold A
        rw [hlevel]
        exact hrank _ (by omega) (by omega)
      have hinc : (∑ r, min (μ r) (layer (i + 1))) - (∑ r, min (μ r) (layer i)) ≤
          (A.card : ℝ) * ((weight i : ℝ) / 1000000) := by
        rw [← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ r, if layer i < μ r then (weight i : ℝ) / 1000000 else 0 := by
            apply Finset.sum_le_sum
            intro r _
            split
            · rename_i hr
              rw [min_eq_right hr.le]
              exact (sub_le_sub_right (min_le_right _ _) _).trans (layer_step hi₀)
            · rename_i hr
              rw [min_eq_left (le_of_not_gt hr)]
              exact sub_nonpos.mpr (min_le_left _ _)
          _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hm := mul_le_mul_of_nonneg_right (show (A.card : ℝ) ≤ fifthRankCap e (5 + i)
        by exact_mod_cast hc) (show 0 ≤ (weight i : ℝ) / 1000000 by positivity)
      rw [charge]
      push_cast
      linarith only [ih (by omega), hinc.trans hm]
  have h := hsum 70 le_rfl
  have hlast (r : ZMod e) : min (μ r) (layer 70) = μ r := by
    exact min_eq_left (by simpa [layer] using hcap r)
  simp only [hlast] at h
  have hlt : (42 : ℝ) * charge e 70 < 1000000 * e := by
    exact_mod_cast charge_lt e (List.mem_range.mpr (by omega)) hl he
  linarith only [h, hlt]

end Erdos361.Reciprocal
