module

public import Erdos361.Certificates.Row0Planes.Checker
import Erdos361.Certificates.Dual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness of the planar dual checker -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row0Planes

/-- Interpret one kernel sum as a list sum over the reals. -/
private theorem val_sumW (f : Spec × NQ → NQ) (ws : List (Spec × NQ)) :
    ((sumW f ws).val : ℝ) = (ws.map fun w => ((f w).val : ℝ)).sum := by
  induction ws with
  | nil => simp [sumW, NQ.val_ofNat]
  | cons w ws ih => simp [sumW, NQ.val_add, ih]

/-- Split a weighted list sum of differences. -/
private theorem sum_map_mul_sub (ws : List (Spec × NQ)) (f g h : Spec × NQ → ℝ) :
    (ws.map fun w => f w * (g w - h w)).sum =
      (ws.map fun w => f w * g w).sum - (ws.map fun w => f w * h w).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- A sparse form with indices below `N` is a sum of its total coefficients. -/
private theorem form_eq_sum {N : ℕ} {terms : List (ℕ × NQ)} (h : terms.all (fun t => Nat.blt t.1 N))
    (x : ℕ → ℝ) : form terms x = ∑ j ∈ Finset.range N, ((coeff j terms).val : ℝ) * x j := by
  induction terms with
  | nil => simp [form, coeff, NQ.val_ofNat]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at h
    have hsplit (j : ℕ) : ((coeff j (t :: ts)).val : ℝ) =
        (if t.1 = j then (t.2.val : ℝ) else 0) + (coeff j ts).val := by
      by_cases hj : t.1 = j
      · simp [coeff, hj, NQ.val_add]
      · simp [coeff, hj]
    simp only [form, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih h.2]
    simp only [hsplit, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_range, h.1, ↓reduceIte]

/-- A checked case bounds the total line mass by `1/30` for every nonnegative solution of its
rows. -/
theorem caseOK_sound {q z d k : ℕ} {ws : List (Spec × NQ)} (h : caseOK q z d k ws = true)
    {x : ℕ → ℝ} (hx : ∀ j < 2 * q + 1, 0 ≤ x j) (hrows : RowsHold q z k d x) :
    ∑ i ∈ Finset.range q, x i ≤ 1 / 30 := by
  simp only [caseOK, Bool.and_eq_true, List.all_eq_true, NQ.le_iff, List.mem_range] at h
  obtain ⟨⟨hok, hload⟩, hbound⟩ := h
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
  have hB : (ws.map fun w => wt w * (((row w).bpos.val : ℝ) - (row w).bneg.val)).sum ≤ 1 / 30 := by
    have hr : ((sumW (fun w => NQ.mul w.2 (w.1.row q z k d).bpos) ws).val : ℝ) ≤
        ((NQ.add ⟨1, 29⟩ (sumW (fun w => NQ.mul w.2 (w.1.row q z k d).bneg) ws)).val : ℝ) := by
      exact_mod_cast hbound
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
    _ ≤ 1 / 30 := hB

/-- A checked case list covers every step of `ds` and scale index of its line count and zero
position, and each case bounds the total line mass by `1/30`. -/
theorem casesOK_sound {q z : ℕ} {ds : List ℕ} {cs : List PlaneCase} (h : casesOK q z ds cs = true)
    {d k : ℕ} (hd : d ∈ ds) (hk₁ : 5 ≤ k) (hk₂ : k ≤ 21) {x : ℕ → ℝ}
    (hx : ∀ j < 2 * q + 1, 0 ≤ x j) (hrows : RowsHold q z k d x) :
    ∑ i ∈ Finset.range q, x i ≤ 1 / 30 := by
  simp only [casesOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hkey : (d, k) ∈ caseKeys ds := by
    simp only [caseKeys, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨d, hd, k - 5, by omega, rfl, by omega⟩
  rw [← h.1] at hkey
  obtain ⟨c, hc, hck⟩ := List.mem_map.mp hkey
  simp only [Prod.mk.injEq] at hck
  have hcase := h.2 c hc
  rw [hck.1, hck.2] at hcase
  exact caseOK_sound hcase hx hrows

end Erdos361.Certificates.Row0Planes
