module

public import Erdos361.Certificates.Row20Joint.Data
public import Erdos361.Certificates.Row20Joint.Sound
public import Erdos361.Certificates.Row2Dual.Data
import Erdos361.Certificates.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict dual costs at the ends of the two-sevenths plateau

The same signed rows cover the moving and fixed windows. Their
weighted costs at both ends of each scale interval are strictly
below three fifty-sixths. Interpolation preserves this strict bound.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Row20.Joint

private def strictCosts (c : Cell) : Bool :=
  NQ.lt (costs Row.costLo c) (NQ.ofFrac 3 56) &&
  NQ.lt (costs Row.costHi c) (NQ.ofFrac 3 56)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem joint_costs : cells.all (fun c =>
    !(NQ.le c.sLo (NQ.ofFrac 83 280) && NQ.le (NQ.ofFrac 83 280) c.sHi) ||
      strictCosts c) = true := by
  simp only [cells, List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fixed_costs : Row2.Dual.cells.all strictCosts = true := by
  simp only [Row2.Dual.cells, List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-- The signed loads cover every nonnegative mass. Both endpoint
costs are below the benchmark, so their maximum bounds the sum. -/
private theorem cell_strict {c : Cell} (hc : cellOK c = true) (hs : strictCosts c = true)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {m : ℕ → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hr : RowsHold c t m) : ∑ i ∈ Finset.range c.bins, m i < 3 / 56 := by
  simp only [cellOK, Bool.and_eq_true, List.all_eq_true, NQ.le_iff, List.mem_range] at hc
  have hweights : ∀ r ∈ c.rows, 0 ≤ (r.weight.val : ℝ) :=
    fun r _ => by exact_mod_cast NQ.val_nonneg r.weight
  have hsum := sum_le_of_dual c.rows c.bins (fun r => (r.weight.val : ℝ)) coeff (cost t) m
    hm hweights hr (fun i hi => by
      have h := hc.1.1.1 i hi
      rw [NQ.val_add, NQ.val_ofNat, Nat.cast_one] at h
      have h' : (1 : ℝ) + ((loads Row.neg c i).val : ℝ) ≤ (loads Row.pos c i).val := by
        exact_mod_cast h
      rw [cast_loads, cast_loads] at h'
      rw [cast_load_sub]
      linarith)
  rw [weighted_cost, ← cast_costs, ← cast_costs] at hsum
  simp only [strictCosts, Bool.and_eq_true, NQ.lt_iff] at hs
  set B := max ((costs Row.costLo c).val : ℝ) ((costs Row.costHi c).val : ℝ)
  have hB : B < ((NQ.ofFrac 3 56).val : ℝ) := by
    exact max_lt (by exact_mod_cast hs.1) (by exact_mod_cast hs.2)
  norm_num [NQ.val_ofFrac] at hB
  refine lt_of_le_of_lt (hsum.trans ?_) hB
  have hlo : ((costs Row.costLo c).val : ℝ) ≤ B := le_max_left _ _
  have hhi : ((costs Row.costHi c).val : ℝ) ≤ B := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hhi ht]

/-- The joint cells containing the left cutoff have strict costs. -/
theorem two_band_mid_joint_cost (c : Cell) (hc : c ∈ cells)
    (hsl : (c.sLo.val : ℝ) ≤ 83 / 280) (hsr : (83 : ℝ) / 280 ≤ c.sHi.val)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {m : ℕ → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hr : RowsHold c t m) : ∑ i ∈ Finset.range c.bins, m i < 3 / 56 := by
  have h := List.all_eq_true.mp joint_costs c hc
  have hlo : NQ.le c.sLo (NQ.ofFrac 83 280) = true := by
    rw [NQ.le_iff, ← Rat.cast_le (K := ℝ)]
    norm_num [NQ.val_ofFrac]
    exact hsl
  have hhi : NQ.le (NQ.ofFrac 83 280) c.sHi = true := by
    rw [NQ.le_iff, ← Rat.cast_le (K := ℝ)]
    norm_num [NQ.val_ofFrac]
    exact hsr
  simp only [hlo, hhi, Bool.and_true, Bool.not_true, Bool.false_or] at h
  exact cell_strict (List.all_eq_true.mp cells_ok c hc) h ht ht' hm hr

/-- The fixed cells use the same cost comparison for every scale. -/
theorem two_band_mid_fixed_cost (c : Cell) (hc : c ∈ Row2.Dual.cells)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {m : ℕ → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hr : RowsHold c t m) : ∑ i ∈ Finset.range c.bins, m i < 3 / 56 := by
  have hcheck := Bool.and_eq_true_iff.mp (List.all_eq_true.mp Row2.Dual.cells_ok c hc)
  exact cell_strict hcheck.2 (List.all_eq_true.mp fixed_costs c hc) ht ht' hm hr

end Erdos361.Reciprocal
