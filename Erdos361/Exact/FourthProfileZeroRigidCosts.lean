module

public import Erdos361.Certificates.Row0Planes.Cover
import all Erdos361.Certificates.Row0Planes.Sound
import Erdos361.Certificates.Dual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict cost bounds for two to five parallel lines -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Reciprocal

open Certificates Row0Planes

private def strictPlane (q z : ℕ) (c : PlaneCase) : Bool :=
  NQ.lt (sumW (fun w => NQ.mul w.2 (w.1.row q z c.2.1 c.1).bpos) c.2.2)
    (NQ.add ⟨1, 29⟩ (sumW (fun w => NQ.mul w.2 (w.1.row q z c.2.1 c.1).bneg) c.2.2))

private theorem strict_case {q z d k : ℕ} {ws : List (Spec × NQ)} (h : caseOK q z d k ws = true)
    (hs : strictPlane q z (d, k, ws) = true)
    {x : ℕ → ℝ} (hx : ∀ j < 2 * q + 1, 0 ≤ x j) (hrows : RowsHold q z k d x) :
    ∑ i ∈ Finset.range q, x i < 1 / 30 := by
  simp only [caseOK, Bool.and_eq_true, List.all_eq_true, NQ.le_iff, List.mem_range] at h
  obtain ⟨⟨hok, hload⟩, _⟩ := h
  simp only [strictPlane, NQ.lt_iff] at hs
  let N := 2 * q + 1
  let row (w : Spec × NQ) := w.1.row q z k d
  let wt (w : Spec × NQ) : ℝ := w.2.val
  let c (w : Spec × NQ) (j : ℕ) : ℝ := (coeff j (row w).pos).val - (coeff j (row w).neg).val
  have hw (w : Spec × NQ) : 0 ≤ wt w := by dsimp [wt]; exact_mod_cast w.2.val_nonneg
  have hrow (w : Spec × NQ) (hw : w ∈ ws) :
      ∑ j ∈ Finset.range N, c w j * x j ≤ ((row w).bpos.val : ℝ) - (row w).bneg.val := by
    obtain ⟨hsp, hidx⟩ := hok w hw
    simp only [rowIndicesOK, Bool.and_eq_true] at hidx
    have hr := hrows w.1 hsp
    rw [LinRow.Holds, form_eq_sum hidx.1, form_eq_sum hidx.2, ← Finset.sum_sub_distrib] at hr
    simpa only [c, sub_mul] using hr
  have hloadj (j : ℕ) (hj : j < N) :
      (if j < q then (1 : ℝ) else 0) ≤ (ws.map fun w => wt w * c w j).sum := by
    have hq := hload j hj
    rw [NQ.val_add] at hq
    have hr : ((sumW (fun w => NQ.mul w.2 (coeff j (w.1.row q z k d).neg)) ws).val : ℝ) +
        ((cond (Nat.blt j q) (NQ.ofNat 1) (NQ.ofNat 0)).val : ℝ) ≤
        ((sumW (fun w => NQ.mul w.2 (coeff j (w.1.row q z k d).pos)) ws).val : ℝ) := by
      exact_mod_cast hq
    have hcond : ((cond (Nat.blt j q) (NQ.ofNat 1) (NQ.ofNat 0)).val : ℝ) =
        if j < q then 1 else 0 := by
      by_cases hjq : j < q
      · simp [hjq, NQ.val_ofNat]
      · simp [hjq, NQ.val_ofNat, Nat.blt_eq]
    have hsum : (ws.map fun w => wt w * c w j).sum =
        (ws.map fun w => wt w * ((coeff j (row w).pos).val : ℝ)).sum -
          (ws.map fun w => wt w * ((coeff j (row w).neg).val : ℝ)).sum :=
      sum_map_mul_sub ws wt _ _
    rw [val_sumW, val_sumW, hcond] at hr
    simp only [NQ.val_mul, Rat.cast_mul] at hr
    rw [hsum]
    linarith only [hr]
  have hB : (ws.map fun w => wt w * (((row w).bpos.val : ℝ) - (row w).bneg.val)).sum < 1 / 30 := by
    have hr : ((sumW (fun w => NQ.mul w.2 (w.1.row q z k d).bpos) ws).val : ℝ) <
        ((NQ.add ⟨1, 29⟩ (sumW (fun w => NQ.mul w.2 (w.1.row q z k d).bneg) ws)).val : ℝ) := by
      exact_mod_cast hs
    rw [NQ.val_add, Rat.cast_add, val_sumW, val_sumW] at hr
    simp only [NQ.val_mul, Rat.cast_mul] at hr
    have h30 : (((⟨1, 29⟩ : NQ).val : ℚ) : ℝ) = 1 / 30 := by norm_num [NQ.val, NQ.den]
    have hsplit := sum_map_mul_sub ws wt (fun w => ((row w).bpos.val : ℝ))
      (fun w => ((row w).bneg.val : ℝ))
    rw [hsplit]
    linarith only [hr, h30]
  calc
    ∑ i ∈ Finset.range q, x i = ∑ j ∈ Finset.range N, (if j < q then (1 : ℝ) else 0) * x j := by
      rw [show N = q + (q + 1) by omega, Finset.sum_range_add]
      have h₁ : ∑ j ∈ Finset.range q, (if j < q then (1 : ℝ) else 0) * x j =
          ∑ i ∈ Finset.range q, x i :=
        Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
      have h₂ : ∑ j ∈ Finset.range (q + 1), (if q + j < q then (1 : ℝ) else 0) * x (q + j) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp
      rw [h₁, h₂, add_zero]
    _ ≤ ∑ j ∈ Finset.range N, (ws.map fun w => wt w * c w j).sum * x j :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
        (hloadj j (Finset.mem_range.mp hj)) (hx j (Finset.mem_range.mp hj))
    _ = (ws.map fun w => wt w * ∑ j ∈ Finset.range N, c w j * x j).sum :=
      sum_load_mul ws N wt c x
    _ ≤ (ws.map fun w => wt w * (((row w).bpos.val : ℝ) - (row w).bneg.val)).sum :=
      List.sum_le_sum fun w hw' => mul_le_mul_of_nonneg_left (hrow w hw') (hw w)
    _ < 1 / 30 := hB

private theorem strict_cases {q z : ℕ} {ds : List ℕ} {cs : List PlaneCase} (h : casesOK q z ds cs = true)
    (hs : cs.all (strictPlane q z) = true)
    {d k : ℕ} (hd : d ∈ ds) (hk₁ : 5 ≤ k) (hk₂ : k ≤ 21) {x : ℕ → ℝ}
    (hx : ∀ j < 2 * q + 1, 0 ≤ x j) (hrows : RowsHold q z k d x) :
    ∑ i ∈ Finset.range q, x i < 1 / 30 := by
  simp only [casesOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hkey : (d, k) ∈ caseKeys ds := by
    simp only [caseKeys, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨d, hd, k - 5, by omega, rfl, by omega⟩
  rw [← h.1] at hkey
  obtain ⟨c, hc, hck⟩ := List.mem_map.mp hkey
  simp only [Prod.mk.injEq] at hck
  have hcase := h.2 c hc
  rw [hck.1, hck.2] at hcase
  have hcost := List.all_eq_true.mp hs c hc
  have heq : c = (d, k, c.2.2) := Prod.ext hck.1 (Prod.ext hck.2 rfl)
  rw [heq] at hcost
  exact strict_case hcase hcost hx hrows

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem strict2_0 : cases2_0.all (strictPlane 2 0) = true := by
  decide +kernel

private theorem strict3_0 : cases3_0.all (strictPlane 3 0) = true := by
  decide +kernel

private theorem strict3_1 : cases3_1.all (strictPlane 3 1) = true := by
  decide +kernel

private theorem strict4_0 : cases4_0.all (strictPlane 4 0) = true := by
  decide +kernel

private theorem strict4_1 : cases4_1.all (strictPlane 4 1) = true := by
  decide +kernel

private theorem strict5_0 : cases5_0.all (strictPlane 5 0) = true := by
  decide +kernel

private theorem strict5_1 : cases5_1.all (strictPlane 5 1) = true := by
  decide +kernel

private theorem strict5_2 : cases5_2.all (strictPlane 5 2) = true := by
  decide +kernel

/-- Every feasible planar solution in the table has total mass strictly below one thirtieth. -/
theorem fourth_rigid_planes {q z d k : ℕ} (hq₂ : 2 ≤ q) (hq₅ : q ≤ 5) (hz : 2 * z < q) (hd : d ∈ steps)
    (htwo : q = 2 → d ≠ 0) (hk₁ : 5 ≤ k) (hk₂ : k ≤ 21) {x : ℕ → ℝ}
    (hx : ∀ j < 2 * q + 1, 0 ≤ x j) (hrows : RowsHold q z k d x) :
    ∑ i ∈ Finset.range q, x i < 1 / 30 := by
  obtain rfl | rfl | rfl | rfl : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  · obtain rfl : z = 0 := by omega
    have hd' : d ∈ smallSteps := by
      rcases List.mem_cons.mp hd with h | h
      · exact absurd h (htwo rfl)
      · exact h
    exact strict_cases cases2_0_ok strict2_0 hd' hk₁ hk₂ hx hrows
  · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
    · exact strict_cases cases3_0_ok strict3_0 hd hk₁ hk₂ hx hrows
    · exact strict_cases cases3_1_ok strict3_1 hd hk₁ hk₂ hx hrows
  · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
    · exact strict_cases cases4_0_ok strict4_0 hd hk₁ hk₂ hx hrows
    · exact strict_cases cases4_1_ok strict4_1 hd hk₁ hk₂ hx hrows
  · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    · exact strict_cases cases5_0_ok strict5_0 hd hk₁ hk₂ hx hrows
    · exact strict_cases cases5_1_ok strict5_1 hd hk₁ hk₂ hx hrows
    · exact strict_cases cases5_2_ok strict5_2 hd hk₁ hk₂ hx hrows

end Erdos361.Reciprocal
