module

public import Erdos361.Certificates.Row6Small.Rows
import Erdos361.Certificates.Row6Small.Cells
import all Erdos361.Certificates.Row6Small.Cover
import all Erdos361.Certificates.Row6Small.Sound
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict bounds for the row 6 small cells

The endpoint costs lie strictly below the benchmark. Retaining the
weighted bound in the cell proof gives the strict inequality throughout.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row6Small

open Row6PairCap (smallClasses)
open Row6Short (prefixZero_nonneg prefixZero_eq pos_convex cast_nonneg bound)

private def strictCosts (c : Cell) : Bool :=
  NQ.lt (cost c c.lo c.rows) bound && NQ.lt (cost c c.hi c.rows) bound

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cells_strict : cells.all strictCosts = true := by
  decide +kernel

private theorem strict_cell {c : Cell} (hc : cellOK c = true)
    (hs : strictCosts c = true) {a : ℝ} (ha : 0 < a)
    (hlo : (c.lo.val : ℝ) ≤ a) (hhi : a ≤ c.hi.val) {P : ℝ → ℝ} (h : SmallRows a P) :
    P (37 / 84) < 3 / 28 := by
  simp only [cellOK, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hlt, hrows⟩, hgridLoads⟩, htopLoads⟩, -⟩, -⟩ := hc
  have hlt' : (c.lo.val : ℝ) < c.hi.val := by exact_mod_cast (NQ.lt_iff _ _).mp hlt
  -- Write the scale between the ends.
  set θ := ((c.hi.val : ℝ) - a) / (c.hi.val - c.lo.val) with hθ
  have hd : (0 : ℝ) < c.hi.val - c.lo.val := by linarith
  have hθ₀ : 0 ≤ θ := div_nonneg (by linarith) hd.le
  have hθ₁ : θ ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have ha_eq : a = θ * c.lo.val + (1 - θ) * c.hi.val := by
    rw [hθ]
    field_simp
    ring
  -- The profile vanishes at nonpositive arguments and is nonnegative.
  have hz0 (t : ℝ) (ht : t ≤ 0) : P t = 0 := h.zero t (ht.trans ha.le)
  have hP0 (t : ℝ) : 0 ≤ P t := by
    rcases le_total t 0 with ht | ht
    · rw [hz0 t ht]
    · simpa only [hz0 0 le_rfl] using h.mono ht
  -- A point is convex in the scale, and the checked order conditions hold at the scale.
  have hvalue (x : Pt) :
      valueR c a x ≤ θ * valueR c c.lo.val x + (1 - θ) * valueR c c.hi.val x := by
    have e := rawR_affine c θ c.lo.val c.hi.val x
    rw [← ha_eq] at e
    simp only [valueR]
    rw [e]
    exact pos_convex hθ₀ hθ₁
  have hbelow (x y : Pt) (h₁ : belowAt c c.lo x y = true) (h₂ : belowAt c c.hi x y = true) :
      valueR c a x ≤ valueR c a y := by
    have e₁ := rawR_affine c θ c.lo.val c.hi.val x
    have e₂ := rawR_affine c θ c.lo.val c.hi.val y
    rw [← ha_eq] at e₁ e₂
    have hl := mul_le_mul_of_nonneg_left (rawR_le_of_belowAt h₁) hθ₀
    have hh := mul_le_mul_of_nonneg_left (rawR_le_of_belowAt h₂) hθ'
    exact max_le_max le_rfl (by linarith)
  -- Moving a point down by `p a` gives the window of the period `p a`.
  have hshift (x : Pt) (p : ℕ) : P (valueR c a (x.shift p)) = P (valueR c a x - p * a) := by
    have hraw : rawR c a (x.shift p) = rawR c a x - p * a := by
      cases x <;> simp only [rawR, anchorR, Pt.shift, Pt.index] <;> push_cast <;> ring
    have hp : (0 : ℝ) ≤ p * a := by positivity
    simp only [valueR, hraw]
    rcases le_total (rawR c a x) 0 with hx | hx
    · rw [max_eq_left hx, max_eq_left (by linarith : rawR c a x - p * a ≤ 0), hz0 0 le_rfl,
        hz0 _ (by linarith : (0 : ℝ) - p * a ≤ 0)]
    · rw [max_eq_right hx]
      rcases le_total (rawR c a x - p * a) 0 with hy | hy
      · rw [max_eq_left hy, hz0 0 le_rfl, hz0 _ hy]
      · rw [max_eq_right hy]
  -- The grid vanishes past the checked grid when the cell says so.
  have hgrid (j : ℕ) (hj : c.size + 1 ≤ j) (hz : zeroOK c = true) :
      P (valueR c a (.grid j)) = 0 := by
    simp only [zeroOK, Bool.and_eq_true] at hz
    have hend (b : NQ) (hb : NQ.le (value c b (.grid (Nat.succ c.size))) b = true) :
        valueR c b.val (.grid (c.size + 1)) ≤ b.val := by
      have h' := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hb)
      rwa [cast_value] at h'
    have hl := mul_le_mul_of_nonneg_left (hend _ hz.1) hθ₀
    have hh := mul_le_mul_of_nonneg_left (hend _ hz.2) hθ'
    have hv := hvalue (.grid (c.size + 1))
    have hmono : valueR c a (.grid j) ≤ valueR c a (.grid (c.size + 1)) := by
      apply max_le_max le_rfl
      simp only [rawR, anchorR, Pt.index]
      have : ((c.size + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith
    exact h.zero _ (by linarith)
  -- The values at the point codes.
  let m (n : ℕ) : ℝ :=
    if n % 2 = 0 then (if n / 2 ≤ c.size then P (valueR c a (.grid (n / 2))) else 0)
    else (if n / 2 ≤ c.tops then P (valueR c a (.top (n / 2))) else 0)
  have hm (n : ℕ) : 0 ≤ m n := by
    simp only [m]
    split_ifs <;> first | exact hP0 _ | exact le_rfl
  have hcode (x : Pt) (hx : pointOK c x = true) : m x.code = P (valueR c a x) := by
    cases x with
    | grid j =>
      have h₁ : 2 * j % 2 = 0 := by omega
      have h₂ : 2 * j / 2 = j := by omega
      simp only [pointOK, Bool.or_eq_true, Nat.ble_eq] at hx
      by_cases hj : j ≤ c.size
      · simp only [Pt.code, m, h₁, h₂, hj, ↓reduceIte]
      · simp only [Pt.code, m, h₁, h₂, hj, ↓reduceIte]
        exact (hgrid j (by omega) (hx.resolve_left hj)).symm
    | top j =>
      have h₁ : (2 * j + 1) % 2 = 1 := by omega
      have h₂ : (2 * j + 1) / 2 = j := by omega
      simp only [pointOK, Nat.ble_eq] at hx
      simp only [Pt.code, m, h₁, h₂, hx, one_ne_zero, ↓reduceIte]
  have hmap (L : List Pt) (hL : ∀ x ∈ L, pointOK c x = true) :
      ((L.map Pt.code).map m).sum = (L.map fun x => P (valueR c a x)).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun x hx => hcode x (hL x hx)
  -- Each row holds at the scale.
  have hrow (r : WeightedRow) (hr : r ∈ c.rows) : rowValue m r.1 ≤ rowRhs c a r.1 := by
    obtain ⟨r, w⟩ := r
    obtain ⟨hok, hpts⟩ : rowOK c r = true ∧ ∀ x ∈ r.plus ++ r.minus, pointOK c x = true := by
      simpa only [Bool.and_eq_true, List.all_eq_true] using hrows (r, w) hr
    have hval : rowValue m r = (r.plus.map fun x => P (valueR c a x)).sum -
        (r.minus.map fun x => P (valueR c a x)).sum := by
      rw [rowValue, hmap _ fun x hx => hpts x (List.mem_append_left _ hx),
        hmap _ fun x hx => hpts x (List.mem_append_right _ hx)]
    simp only
    rw [hval]
    cases r with
    | lev x =>
      simp only [Row.plus, Row.minus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, sub_zero, rowRhs]
      rcases lt_or_ge 0 (rawR c a x) with hx | hx
      · rw [show valueR c a x = rawR c a x from max_eq_right hx.le, prefixZero_eq hx]
        exact h.lev _ hx
      · rw [show valueR c a x = 0 from max_eq_left hx, hz0 0 le_rfl]
        exact prefixZero_nonneg _
    | pos x =>
      simp only [Row.plus, Row.minus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, sub_zero, rowRhs]
      rcases le_or_gt (rawR c a x) a with hx | hx
      · rw [h.zero (valueR c a x) (max_le ha.le hx)]
        exact le_max_left _ _
      · rw [show valueR c a x = rawR c a x from max_eq_right (ha.le.trans hx.le)]
        have hlip := h.lipschitz a (rawR c a x) hx.le
        rw [h.zero a le_rfl] at hlip
        exact (by linarith : P (rawR c a x) ≤ rawR c a x - a).trans (le_max_right _ _)
    | mono x y =>
      simp only [rowOK, Bool.and_eq_true] at hok
      have hxy : P (valueR c a x) ≤ P (valueR c a y) := h.mono (hbelow x y hok.1 hok.2)
      simp only [Row.plus, Row.minus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, rowRhs]
      linarith
    | half p x =>
      simp only [rowOK, Bool.and_eq_true, Nat.ble_eq] at hok
      obtain ⟨⟨hp, hl⟩, hh⟩ := hok
      have hend (b : NQ) (hb : halfOK c b p x = true) :
          2 * valueR c b.val x ≤ 1 + p * b.val := by
        have h' := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hb)
        simp only [NQ.val_nsmul, NQ.val_add, NQ.val_ofNat] at h'
        push_cast at h'
        rw [cast_value] at h'
        exact h'
      have hl' := mul_le_mul_of_nonneg_left (hend _ hl) hθ₀
      have hh' := mul_le_mul_of_nonneg_left (hend _ hh) hθ'
      have hv := hvalue x
      have e : (1 : ℝ) + p * a = θ * (1 + p * c.lo.val) + (1 - θ) * (1 + p * c.hi.val) := by
        rw [ha_eq]
        ring
      have hhalf := h.half p (valueR c a x) hp (le_max_left _ _) (by linarith)
      simp only [Row.plus, Row.minus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, rowRhs]
      rw [hshift x p]
      exact hhalf
    | one x =>
      simp only [Row.plus, Row.minus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, rowRhs]
      rw [hshift x 1, Nat.cast_one, one_mul]
      have hlip := h.lipschitz (valueR c a x - a) (valueR c a x) (by linarith)
      linarith
    | window p x y =>
      simp only [rowOK, Bool.and_eq_true, Nat.ble_eq] at hok
      obtain ⟨⟨hp, h₁⟩, h₂⟩ := hok
      have hw := h.window p _ _ hp (hbelow x y h₁ h₂)
      simp only [Row.plus, Row.minus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, rowRhs]
      rw [hshift x p, hshift y p]
      linarith
    | pair p x y k =>
      rcases hk : smallClasses[k]? with _ | ⟨l, C⟩
      · simp [rowOK, hk] at hok
      · simp only [rowOK, hk, Bool.and_eq_true, Nat.ble_eq] at hok
        obtain ⟨⟨⟨⟨hp, hpl⟩, hl⟩, hbl⟩, hbh⟩ := hok
        have hend (b : NQ) (hb : budgetOK c b p x y C = true) :
            valueR c b.val x + valueR c b.val y ≤ (1 + p * b.val) / 2 ∧
              valueR c b.val x + valueR c b.val y ≤ C.val + 3 * (p * b.val) / 2 := by
          have h' := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hb)
          simp only [NQ.val_add, NQ.val_min, NQ.val_divNat, NQ.val_nsmul, NQ.val_ofNat,
            Rat.cast_add, Rat.cast_min, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
            Nat.mul_eq] at h'
          rw [cast_value, cast_value] at h'
          push_cast at h'
          constructor
          · linarith [h'.trans (min_le_left _ _)]
          · linarith [h'.trans (min_le_right _ _)]
        obtain ⟨hl₁, hl₂⟩ := hend _ hbl
        obtain ⟨hh₁, hh₂⟩ := hend _ hbh
        have hvx := hvalue x
        have hvy := hvalue y
        have e₁ : (1 + p * a) / 2 =
            θ * ((1 + p * c.lo.val) / 2) + (1 - θ) * ((1 + p * c.hi.val) / 2) := by
          rw [ha_eq]
          ring
        have e₂ : (C.val : ℝ) + 3 * (p * a) / 2 =
            θ * (C.val + 3 * (p * c.lo.val) / 2) + (1 - θ) * (C.val + 3 * (p * c.hi.val) / 2) := by
          rw [ha_eq]
          ring
        have hbud : valueR c a x + valueR c a y ≤
            min ((1 + p * a) / 2) (C.val + 3 * (p * a) / 2) := by
          refine le_min ?_ ?_
          · rw [e₁]
            nlinarith [mul_le_mul_of_nonneg_left hl₁ hθ₀, mul_le_mul_of_nonneg_left hh₁ hθ']
          · rw [e₂]
            nlinarith [mul_le_mul_of_nonneg_left hl₂ hθ₀, mul_le_mul_of_nonneg_left hh₂ hθ']
        have hp₁ : (p : ℝ) * a < 1 := by
          have h' := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hpl)
          rw [NQ.val_nsmul, NQ.val_ofNat] at h'
          push_cast at h'
          have : (p : ℝ) * a ≤ p * c.hi.val := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg p)
          linarith
        have hla : (l.val : ℝ) ≤ a :=
          le_trans (by exact_mod_cast (NQ.le_iff _ _).mp hl) hlo
        have hpair := h.pair (l, C) (List.mem_of_getElem? hk) hla p (valueR c a x)
          (valueR c a y) hp hp₁ (le_max_left _ _) (le_max_left _ _) hbud
        simp only [Row.plus, Row.minus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, rowRhs]
        rw [hshift x p, hshift y p]
        linarith
    | shell =>
      simp only [Row.plus, Row.minus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, rowRhs]
      have hoff : 0 ≤ offsetR c a :=
        add_nonneg (cast_nonneg _) (mul_nonneg (cast_nonneg _) ha.le)
      have htop : valueR c a (.top 0) = 37 / 84 := by
        show max 0 (37 / 84 - ((0 : ℕ) : ℝ) * a) = 37 / 84
        rw [Nat.cast_zero, zero_mul, sub_zero]
        exact max_eq_right (by norm_num)
      have hgrid0 : valueR c a (.grid 0) = offsetR c a := by
        show max 0 (offsetR c a - ((0 : ℕ) : ℝ) * a) = offsetR c a
        rw [Nat.cast_zero, zero_mul, sub_zero]
        exact max_eq_right hoff
      rw [htop, hgrid0]
      rcases le_total (offsetR c a) (37 / 84) with ho | ho
      · exact (h.lipschitz _ _ ho).trans (le_max_right _ _)
      · have := h.mono ho
        linarith [le_max_left 0 (37 / 84 - offsetR c a)]
  -- The loads.
  have hload (n : ℕ) (_ : n < 2 * (c.size + c.tops + 1)) : m n = 0 ∨
      (if n = 1 then (1 : ℝ) else 0) ≤
        (c.rows.map fun r => (r.2.val : ℝ) * ((((r.1.plus.map Pt.code).count n : ℕ) : ℝ) -
          (((r.1.minus.map Pt.code).count n : ℕ) : ℝ))).sum := by
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
    · have h₁ : 2 * j % 2 = 0 := by omega
      have h₂ : 2 * j / 2 = j := by omega
      by_cases hj : j ≤ c.size
      · exact Or.inr (load_real (x := .grid j) (hgridLoads j (List.mem_range.mpr (by omega))))
      · exact Or.inl (by simp only [m, h₁, h₂, hj, ↓reduceIte])
    · have h₁ : (2 * j + 1) % 2 = 1 := by omega
      have h₂ : (2 * j + 1) / 2 = j := by omega
      by_cases hj : j ≤ c.tops
      · exact Or.inr (load_real (x := .top j) (htopLoads j (List.mem_range.mpr (by omega))))
      · exact Or.inl (by simp only [m, h₁, h₂, hj, one_ne_zero, ↓reduceIte])
  have hzero (n : ℕ) (hn : 2 * (c.size + c.tops + 1) ≤ n) : m n = 0 := by
    have h₁ : ¬ n / 2 ≤ c.size := by omega
    have h₂ : ¬ n / 2 ≤ c.tops := by omega
    simp only [m, h₁, h₂, ↓reduceIte, ite_self]
  have hm1 : m 1 = P (37 / 84) := by
    have := hcode (.top 0) (by simp [pointOK])
    rw [show (Pt.top 0).code = 1 from rfl] at this
    rw [this]
    congr 1
    show max 0 (37 / 84 - ((0 : ℕ) : ℝ) * a) = 37 / 84
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact max_eq_right (by norm_num)
  -- The dual bound and the convexity of the cost.
  have hdual := value_le_cost c.rows _ m (rowRhs c a) hm hzero hrow hload (by omega)
  have hconv := cost_convex c c.rows (a := c.lo.val) (b := c.hi.val) hθ₀ hθ₁
  rw [← ha_eq] at hconv
  obtain ⟨hl, hh⟩ := Bool.and_eq_true_iff.mp hs
  have hcl := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hl)
  have hch := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hh)
  rw [cast_cost, Row6Short.bound_val] at hcl hch
  rw [hm1] at hdual
  refine lt_of_le_of_lt (hdual.trans hconv) ?_
  rcases hθ₀.eq_or_lt with hθz | hθp
  · simpa only [← hθz, zero_mul, sub_zero, one_mul, zero_add] using hch
  · linarith only [mul_lt_mul_of_pos_left hcl hθp,
      mul_le_mul_of_nonneg_left hch.le (sub_nonneg.mpr hθ₁)]

/-- Every profile satisfying the small rows lies strictly below the second switch. -/
theorem profile_lt_of_smallRows {a : ℝ} (ha₀ : 1 / 200 ≤ a) (ha₁ : a ≤ 1 / 24) {P : ℝ → ℝ}
    (h : SmallRows a P) : P (37 / 84) < 3 / 28 := by
  have hstart : (((⟨1, 199⟩ : NQ).val : ℚ) : ℝ) = 1 / 200 := by norm_num [NQ.val, NQ.den]
  obtain ⟨c, hc, hlo, hhi⟩ := exists_cell_of_chainOK cells ⟨1, 199⟩ cells_chain
    (by simp [cells, cells0]) a (hstart ▸ ha₀) ha₁
  exact strict_cell (List.all_eq_true.mp cells_ok c hc)
    (List.all_eq_true.mp cells_strict c hc) (by linarith) hlo hhi h

end Erdos361.Certificates.Row6Small
