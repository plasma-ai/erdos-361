module

public import Erdos361.Certificates.Row6Short.Rows
import Erdos361.Certificates.Row6Short.Cells
import all Erdos361.Certificates.Row6Short.Cover
import all Erdos361.Certificates.Row6Short.Sound
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict bounds for the row 6 short cells

The endpoint costs lie strictly below the benchmark. Retaining the
weighted bound in the cell proof gives the strict inequality throughout.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row6Short

private def strictCosts (c : Cell) : Bool :=
  NQ.lt (cost c.lo c.rows) bound && NQ.lt (cost c.hi c.rows) bound

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cells_strict : cells.all strictCosts = true := by
  decide +kernel

private theorem strict_cell {c : Cell} (hc : cellOK c = true)
    (hs : strictCosts c = true) {Y : ℝ} (hlo : (c.lo.val : ℝ) ≤ Y)
    (hhi : Y ≤ c.hi.val) {P : ℝ → ℝ} (h : ShortRows Y P) : P (37 / 84) < 3 / 28 := by
  simp only [cellOK, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hlt, hgrid⟩, hrows⟩, hloads⟩, -⟩, -⟩ := hc
  have hlt' : (c.lo.val : ℝ) < c.hi.val := by exact_mod_cast (NQ.lt_iff _ _).mp hlt
  -- Write the scale between the ends.
  set θ := ((c.hi.val : ℝ) - Y) / (c.hi.val - c.lo.val) with hθ
  have hd : (0 : ℝ) < c.hi.val - c.lo.val := by linarith
  have hθ₀ : 0 ≤ θ := div_nonneg (by linarith) hd.le
  have hθ₁ : θ ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hY : Y = θ * c.lo.val + (1 - θ) * c.hi.val := by
    rw [hθ]
    field_simp
    ring
  have hY₀ : 0 < Y := lt_of_lt_of_le (by
    have := (NQ.le_iff _ _).mp hgrid
    have h' : (37 / 84 : ℝ) ≤ (c.size + 1) * c.lo.val := by
      have := (Rat.cast_le (K := ℝ)).mpr this
      rw [NQ.val_nsmul, cutoff_val] at this
      push_cast at this
      linarith
    nlinarith) hlo
  -- The grid values and their vanishing past the grid.
  let m (j : ℕ) : ℝ := P (37 / 84 - j * Y)
  have hm (j : ℕ) : 0 ≤ m j := h.nonneg _
  have hzero (x : ℕ) (hx : c.size + 1 ≤ x) : m x = 0 := by
    apply h.zero
    have h' := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hgrid)
    rw [NQ.val_nsmul, cutoff_val] at h'
    push_cast at h'
    have hx' : ((c.size : ℝ) + 1) ≤ x := by exact_mod_cast hx
    nlinarith
  -- Each row holds at the scale.
  have hrow (r : WeightedRow) (hr : r ∈ c.rows) : rowValue m r.1 ≤ rowRhs Y r.1 := by
    obtain ⟨r, w⟩ := r
    have hok := hrows (r, w) hr
    cases r with
    | lev j =>
      simp only [rowValue, Row.plus, Row.minus, rowRhs, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, sub_zero, m]
      rcases lt_or_ge 0 (37 / 84 - j * Y) with ht | ht
      · rw [prefixZero_eq ht]
        exact h.lev _ ht
      · rw [h.zero _ ht]
        exact prefixZero_nonneg _
    | site j =>
      simp only [rowValue, Row.plus, Row.minus, rowRhs, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, sub_zero, m]
      exact h.site _
    | pair p i k =>
      simp only [rowOK, Bool.and_eq_true, Nat.ble_eq] at hok
      obtain ⟨⟨⟨hp, hpl⟩, hbl⟩, hbh⟩ := hok
      have hbud := budget_between hθ₀ hθ₁ hbl hbh
      rw [← hY] at hbud
      have hpY : 0 < (p : ℝ) * Y := mul_pos (by exact_mod_cast hp) hY₀
      -- A window at a negative cutoff is empty, as is the window at zero.
      have hwin (j : ℕ) : m j - m (j + p) =
          P (max 0 (37 / 84 - j * Y)) - P (max 0 (37 / 84 - j * Y) - p * Y) := by
        simp only [m]
        rcases le_total (37 / 84 - j * Y) 0 with hj | hj
        · have h₁ : 37 / 84 - ((j + p : ℕ) : ℝ) * Y ≤ 0 := by
            push_cast
            nlinarith
          have h₂ : (0 : ℝ) - p * Y ≤ 0 := by linarith
          rw [max_eq_left hj, h.zero _ hj, h.zero _ h₁, h.zero 0 le_rfl, h.zero _ h₂]
        · rw [max_eq_right hj]
          congr 2
          push_cast
          ring
      have hp₁ : (p : ℝ) * Y < 1 := by
        have h' := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hpl)
        rw [NQ.val_nsmul, NQ.val_ofNat] at h'
        push_cast at h'
        nlinarith
      have hpair := h.pair p _ _ hp hp₁ (le_max_left _ _) (le_max_left _ _) hbud
      simp only [rowValue, Row.plus, Row.minus, rowRhs, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      linarith [hwin i, hwin k]
  -- The loads.
  have hload (j : ℕ) (hj : j < c.size + 1) : (if j = 0 then (1 : ℝ) else 0) ≤
      (c.rows.map fun r => (r.2.val : ℝ) * ((r.1.plus.count j : ℝ) -
        (r.1.minus.count j : ℝ))).sum := by
    have h' := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp
      (hloads j (List.mem_range.mpr hj)))
    rw [NQ.val_add] at h'
    push_cast at h'
    rw [cast_load, cast_load] at h'
    have hsplit : (c.rows.map fun r => (r.2.val : ℝ) * ((r.1.plus.count j : ℝ) -
        (r.1.minus.count j : ℝ))).sum =
        (c.rows.map fun r => (r.2.val : ℝ) * (r.1.plus.count j : ℝ)).sum -
          (c.rows.map fun r => (r.2.val : ℝ) * (r.1.minus.count j : ℝ)).sum := by
      exact sum_map_mul_sub c.rows (fun r => (r.plus.count j : ℝ))
        (fun r => (r.minus.count j : ℝ))
    rw [hsplit]
    have hcond : (((cond (Nat.beq j 0) (NQ.ofNat 1) (NQ.ofNat 0)).val : ℚ) : ℝ) =
        if j = 0 then 1 else 0 := by
      by_cases hj0 : j = 0
      · subst hj0
        simp [NQ.val_ofNat]
      · have : Nat.beq j 0 = false := by
          cases j with
          | zero => exact absurd rfl hj0
          | succ j => rfl
        simp [this, hj0, NQ.val_ofNat]
    rw [hcond] at h'
    linarith
  -- The dual bound and the convexity of the cost.
  have hdual := value_le_cost c.rows c.size m (rowRhs Y) hm hzero hrow hload
  have hconv := cost_convex c.rows (a := c.lo.val) (b := c.hi.val) hθ₀ hθ₁
  rw [← hY] at hconv
  obtain ⟨hl, hh⟩ := Bool.and_eq_true_iff.mp hs
  have hcl := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hl)
  have hch := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hh)
  rw [cast_cost, bound_val] at hcl hch
  have hm0 : m 0 = P (37 / 84) := by simp [m]
  rw [hm0] at hdual
  refine lt_of_le_of_lt (hdual.trans hconv) ?_
  rcases hθ₀.eq_or_lt with hθz | hθp
  · simpa only [← hθz, zero_mul, sub_zero, one_mul, zero_add] using hch
  · linarith only [mul_lt_mul_of_pos_left hcl hθp,
      mul_le_mul_of_nonneg_left hch.le (sub_nonneg.mpr hθ₁)]

/-- Every profile satisfying the short rows lies strictly below the second switch. -/
theorem profile_lt_of_shortRows {Y : ℝ} (hY₀ : 1 / 200 ≤ Y) (hY₁ : Y ≤ 1 / 100) {P : ℝ → ℝ}
    (h : ShortRows Y P) : P (37 / 84) < 3 / 28 := by
  have hstart : (((⟨1, 199⟩ : NQ).val : ℚ) : ℝ) = 1 / 200 := by norm_num [NQ.val, NQ.den]
  obtain ⟨c, hc, hlo, hhi⟩ := exists_cell_of_chainOK cells ⟨1, 199⟩ cells_chain
    (by simp [cells, cells0]) Y (hstart ▸ hY₀) hY₁
  exact strict_cell (List.all_eq_true.mp cells_ok c hc)
    (List.all_eq_true.mp cells_strict c hc) hlo hhi h

end Erdos361.Certificates.Row6Short
