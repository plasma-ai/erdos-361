module

public import Erdos361.Certificates.SmallScale.Checker
import Erdos361.Certificates.Dual
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Soundness of the small-scale checker

`checkCell_sound`: with a correct rank table, a cell that passes `checkCell` has `⌈S/l⌉`
bins, its last bin stays below `S` across the cell, and masses that satisfy its rows have
total at most `B`. The proof applies `sum_le_of_dual` with the cell's multipliers and
claimed bounds. `chainOK_cover` finds the cell of a chain that contains a given scale.

The kernel definitions agree with those of `Rows` on the values of their arguments,
provided the period is positive and the bins have nonnegative heights, which `checkCell`
tests.
-/

@[expose] public section

namespace Erdos361.Certificates.SmallScale

namespace Kernel

/-- The value of `anchor`. -/
theorem val_anchor : anchor.val = SmallScale.anchor := by
  norm_num [anchor, SmallScale.anchor, NQ.val, NQ.den]

/-- The value of `zero`. -/
theorem val_zero : zero.val = 0 := by
  norm_num [zero, NQ.val, NQ.den]

/-- The value of `one`. -/
theorem val_one : one.val = 1 := by
  norm_num [one, NQ.val, NQ.den]

/-- The value of `half`. -/
theorem val_half : half.val = 1 / 2 := by
  norm_num [half, NQ.val, NQ.den]

/-- The value of `quarter`. -/
theorem val_quarter : quarter.val = 1 / 4 := by
  norm_num [quarter, NQ.val, NQ.den]

/-- `conductorTable` has the values of `SmallScale.conductorTable`. -/
theorem conductorTable_val :
    conductorTable.map (fun p => (p.1, p.2.val)) = SmallScale.conductorTable := by
  norm_num [conductorTable, SmallScale.conductorTable, NQ.val, NQ.den]

/-- `lookup` agrees with `List.lookup` on values. -/
theorem lookup_val (e : ℕ) (t : List (ℕ × NQ)) :
    (lookup e t).map NQ.val = (t.map fun p => (p.1, p.2.val)).lookup e := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    by_cases h : e = p.1
    · simp [lookup, h]
    · have hb : (e == p.1) = false := by simpa using h
      simp [lookup, List.lookup, h, hb, ih]

/-- An order found by `lookup` is listed with its value. -/
theorem lookup_mem {e : ℕ} {c : NQ} :
    ∀ {t : List (ℕ × NQ)}, lookup e t = some c → (e, c) ∈ t
  | [], h => by simp [lookup] at h
  | p :: t, h => by
    rw [lookup, cond_beq] at h
    split_ifs at h with he
    · cases h
      simp [he]
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- `conductor` agrees with `SmallScale.conductor` on values. -/
theorem conductor_val (e : ℕ) : (conductor e).map NQ.val = SmallScale.conductor e := by
  rw [conductor, lookup_val, conductorTable_val]
  rfl

/-- `min a (max x 0) = max 0 (min a x)` for `0 ≤ a`. -/
theorem min_max_zero {a x : ℚ} (ha : 0 ≤ a) :
    Min.min a (Max.max x 0) = Max.max 0 (Min.min a x) := by
  rw [min_max_distrib_left, min_eq_right ha, max_comm]

/-- `gainOne` computes `SmallScale.gainOne` for a positive period. -/
theorem val_gainOne {w y c : NQ} (hy : 0 < y.val) :
    (gainOne w y c).val = SmallScale.gainOne w.val y.val c.val := by
  have h2y : (0 : ℚ) < 2 * y.val := by positivity
  rw [gainOne, SmallScale.gainOne]
  cases h : NQ.le (NQ.nsmul 2 w) (NQ.add c y)
  · rw [NQ.le_eq, NQ.val_nsmul, NQ.val_add, decide_eq_false_iff_not] at h
    push_cast at h
    rw [ite_eq_right (by linarith), Bool.cond_false, NQ.val_min, NQ.val_div, NQ.val_tsub,
      NQ.val_add, NQ.val_nsmul, NQ.val_nsmul, val_quarter, ← min_max_zero (by norm_num)]
    push_cast
    congr 2
    rw [← max_div_div_right h2y.le, zero_div]
    congr 1
    field_simp
    ring
  · rw [NQ.le_iff, NQ.val_nsmul, NQ.val_add] at h
    push_cast at h
    rw [ite_eq_left (by linarith), Bool.cond_true, val_half]

/-- `gainPair` computes `SmallScale.gainPair` for a positive period. -/
theorem val_gainPair {u v y c : NQ} (hy : 0 < y.val) :
    (gainPair u v y c).val = SmallScale.gainPair u.val v.val y.val c.val := by
  rw [gainPair, SmallScale.gainPair]
  cases h : NQ.le (NQ.add u v) (NQ.add c y)
  · rw [NQ.le_eq, NQ.val_add, NQ.val_add, decide_eq_false_iff_not] at h
    simp only [ite_eq_right (show ¬u.val + v.val - y.val ≤ c.val by linarith), Bool.cond_false,
      NQ.val_min, NQ.val_div, NQ.val_tsub, NQ.val_add, NQ.val_nsmul, val_half]
    rw [← min_max_zero (by norm_num)]
    push_cast
    congr 2
    rw [← max_div_div_right hy.le, zero_div]
    congr 1
    field_simp
    ring
  · rw [NQ.le_iff, NQ.val_add, NQ.val_add] at h
    rw [ite_eq_left (by linarith), Bool.cond_true, val_one]

/-- `gain` computes `SmallScale.gain` for a positive period. -/
theorem val_gain {u v y c : NQ} (h k : ℕ) (hy : 0 < y.val) :
    (gain u v y h k c).val = SmallScale.gain u.val v.val y.val h k c.val := by
  rw [gain, SmallScale.gain, cond_beq]
  split_ifs <;>
    simp only [NQ.val_nsmul, NQ.val_max, NQ.val_add, val_gainOne hy, val_gainPair hy]

/-- `height` is the height of `Rows` while it is nonnegative. -/
theorem val_height {l : NQ} {i : ℕ} (h : i * l.val ≤ SmallScale.anchor) :
    (height l i).val = SmallScale.height l.val i := by
  rw [height, NQ.val_tsub, val_anchor, NQ.val_nsmul, max_eq_left (sub_nonneg.mpr h),
    SmallScale.height]

/-- `inclusion` is the inclusion count of `Rows` while both prefixes have nonnegative
heights at their endpoints. -/
theorem inclusion_eq {l r : NQ} {i j : ℕ} (hi : i * r.val ≤ SmallScale.anchor)
    (hj : j * l.val ≤ SmallScale.anchor) :
    inclusion l r i j = SmallScale.inclusion l.val r.val i j := by
  rw [inclusion, SmallScale.inclusion, NQ.floorNat_eq, NQ.val_div, NQ.val_tsub, val_anchor,
    NQ.val_nsmul, val_height hj, max_eq_left (sub_nonneg.mpr hi), SmallScale.height]

/-- A table entry found by `find` belongs to the table and has the keys searched for. -/
theorem find_spec {h k I : ℕ} {x : CapEntry} :
    ∀ {table : List CapEntry}, find h k I table = some x →
      x ∈ table ∧ x.h = h ∧ x.k = k ∧ x.inclusion = I
  | [], hx => by simp [find] at hx
  | y :: ys, hx => by
    rw [find] at hx
    cases hb : (Nat.beq y.h h && Nat.beq y.k k && Nat.beq y.inclusion I)
    · rw [hb, Bool.cond_false] at hx
      obtain ⟨hm, hrest⟩ := find_spec hx
      exact ⟨List.mem_cons_of_mem _ hm, hrest⟩
    · rw [hb, Bool.cond_true, Option.some.injEq] at hx
      subst hx
      simp only [Bool.and_eq_true] at hb
      exact ⟨by simp, Nat.eq_of_beq_eq_true hb.1.1, Nat.eq_of_beq_eq_true hb.1.2,
        Nat.eq_of_beq_eq_true hb.2⟩

/-- `conductorsLE` against the ranks `g p` tests every listed order. -/
theorem conductorsLE_map {u v y T : NQ} {h k : ℕ} (g : ℕ × NQ → ℕ) :
    ∀ {ps : List (ℕ × NQ)}, conductorsLE u v y h k T ps (ps.map g) = true →
      ∀ p ∈ ps, (rankLE (g p) p.1 T || termLE (g p) p.1 (gain u v y h k p.2) T) = true
  | [], _, p, hp => absurd hp List.not_mem_nil
  | q :: ps, hc, p, hp => by
    rw [List.map_cons, conductorsLE, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hc.1
    · exact conductorsLE_map g hc.2 p hp

/-- `literalsLE` tests every listed order. -/
theorem literalsLE_mem {u v y T : NQ} :
    ∀ {es : List ℕ}, literalsLE u v y T es = true → ∀ e ∈ es,
      (rankLE (literalRank e) e T ||
        termLE (literalRank e) e
          (match conductor e with
            | some c => gain u v y 4 4 c
            | none => zero) T) = true
  | [], _, e, he => absurd he List.not_mem_nil
  | d :: es, hl, e, he => by
    rw [literalsLE, Bool.and_eq_true] at hl
    rcases List.mem_cons.mp he with rfl | he
    · exact hl.1
    · exact literalsLE_mem hl.2 e he

/-- A term that passes `rankLE` or `termLE` with fee `fee` is at most `T`. -/
theorem term_le {rank e : ℕ} {fee T : NQ} (he : 0 < e)
    (h : (rankLE rank e T || termLE rank e fee T) = true) :
    ((rank : ℚ) - fee.val) / e ≤ T.val := by
  have hfee := fee.val_nonneg
  rw [div_le_iff₀ (by exact_mod_cast he)]
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [rankLE, NQ.le_iff, NQ.val_ofNat, NQ.val_nsmul] at h
    linarith
  · rw [termLE, NQ.le_iff, NQ.val_ofNat, NQ.val_add, NQ.val_nsmul] at h
    linarith

/-- A fold of `max` stays below a bound on its start and on every term. -/
theorem foldl_max_le {α : Type*} (f : α → ℚ) {T : ℚ} :
    ∀ (xs : List α) (init : ℚ), init ≤ T → (∀ x ∈ xs, f x ≤ T) →
      xs.foldl (fun R x => Max.max R (f x)) init ≤ T
  | [], _, h, _ => h
  | x :: xs, _, h, hx =>
    foldl_max_le f xs _ (max_le h (hx x (by simp))) (fun z hz => hx z (by simp [hz]))

end Kernel

/-- `rankBound` caps the inclusion count at `k` itself. -/
theorem rankBound_min (e h k I : ℕ) : rankBound e h k (min I k) = rankBound e h k I := by
  simp only [rankBound, min_assoc, min_self]

/-- Every quotient order is positive. -/
theorem pos_of_mem_orders {e : ℕ} (he : e ∈ orders) : 0 < e := by
  simp only [orders, List.mem_filter, List.mem_range'_1] at he
  omega

open Kernel in
/-- `capLE` with a correct table bounds `allowed`, for a positive period. -/
theorem capLE_sound {table : List CapEntry} (htable : table.all entryOK = true) {u v y T : NQ}
    {h k I : ℕ} (hy : 0 < y.val) (hcap : capLE table u v y h k I T = true) :
    allowed u.val v.val y.val h k I ≤ T.val := by
  cases hx : find h k (min I k) table with
  | none => simp [capLE, hx] at hcap
  | some x =>
    simp only [capLE, hx, Bool.and_eq_true] at hcap
    obtain ⟨⟨⟨hinit, hbest⟩, hcond⟩, hlit⟩ := hcap
    obtain ⟨hmem, rfl, rfl, hI⟩ := find_spec hx
    have hok := List.all_eq_true.mp htable x hmem
    rw [entryOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hother, hranks⟩ := hok
    rw [hranks] at hcond
    rw [NQ.le_iff] at hbest
    have hcap : orderCap u.val v.val y.val x.h x.k I ≤ T.val := by
      apply foldl_max_le
      · rw [NQ.le_iff] at hinit
        refine le_trans (le_of_eq ?_) hinit
        simp only [NQ.val, NQ.den, Nat.add_eq, Nat.succ_eq_add_one]
        push_cast
        ring
      · intro e he
        have he0 := pos_of_mem_orders he
        have hc := conductor_val e
        cases hce : Kernel.conductor e with
        | none =>
          rw [hce, Option.map_none] at hc
          rcases Bool.or_eq_true_iff.mp (hother e he) with h1 | h1
          · simp [hce] at h1
          · rw [NQ.le_iff, NQ.val_divNat, NQ.val_ofNat, hI, rankBound_min] at h1
            simp only [orderTerm, ← hc]
            linarith
        | some c =>
          rw [hce, Option.map_some] at hc
          have h1 := conductorsLE_map _ hcond (e, c) (lookup_mem hce)
          rw [hI, rankBound_min] at h1
          have h2 := term_le he0 h1
          simp only [orderTerm, ← hc]
          rw [← val_gain _ _ hy, ← sub_div]
          exact h2
    rw [allowed]
    split_ifs with h44
    · obtain ⟨hh, hk⟩ := h44
      rw [hh, hk] at hlit
      rw [hh, hk] at hcap
      rw [hh, hk]
      have hlit : literalsLE u v y T Kernel.literalOrders = true := hlit
      apply foldl_max_le _ _ _ hcap
      intro e he
      have he' : e ∈ Kernel.literalOrders := (List.mem_filter.mp he).1
      have he0 : 0 < e := by
        simp only [Kernel.literalOrders, List.mem_cons, List.not_mem_nil, or_false] at he'
        omega
      have h1 := literalsLE_mem hlit e he'
      have h2 := term_le he0 h1
      have hc := conductor_val e
      rw [literalTerm]
      cases hce : Kernel.conductor e with
      | none =>
        rw [hce, Option.map_none] at hc
        simp only [hce, val_zero] at h2
        simp only [← hc]
        exact h2
      | some c =>
        rw [hce, Option.map_some] at hc
        simp only [hce, val_gain _ _ hy] at h2
        simp only [← hc]
        exact h2
    · exact hcap

/-- Every index below `N` keeps a nonnegative height when `(N - 1) x ≤ S`. -/
theorem index_mul_le {x : ℚ} (hx : 0 ≤ x) {i N : ℕ} (hi : i < N)
    (hN : ((N - 1 : ℕ) : ℚ) * x ≤ anchor) : (i : ℚ) * x ≤ anchor :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_sub_one_of_lt hi) hx) hN

open Kernel in
/-- `admissible` decides `Row.Admissible` while the bins have nonnegative heights. -/
theorem admissible_sound {l : NQ} {N : ℕ} (hN : ((N - 1 : ℕ) : ℚ) * l.val ≤ anchor)
    {row : Row} (h : admissible l N row = true) : row.Admissible l.val N := by
  have hl := l.val_nonneg
  cases row with
  | site i => simpa [admissible, Row.Admissible] using h
  | mono i => simpa [admissible, Row.Admissible] using h
  | pure i h =>
    simp only [admissible, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, NQ.lt_iff, NQ.val_nsmul,
      NQ.val_add, val_one] at h
    obtain ⟨⟨hi, hh⟩, hw⟩ := h
    rw [val_height (index_mul_le hl hi hN)] at hw
    exact ⟨hi, hh, hw⟩
  | pair i j h k =>
    simp only [admissible, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, NQ.lt_iff, NQ.val_nsmul,
      NQ.val_add, val_one] at h
    obtain ⟨⟨⟨⟨hij, hj⟩, hh⟩, hk⟩, hw⟩ := h
    rw [val_height (index_mul_le hl (hij.trans hj) hN), val_height (index_mul_le hl hj hN)] at hw
    exact ⟨hij, hj, hh, hk, hw⟩

open Kernel in
/-- `boundLE` with a correct table bounds the right side of an admissible row. -/
theorem boundLE_sound {table : List CapEntry} (htable : table.all entryOK = true)
    {l r b : NQ} {N : ℕ} (hl : 0 < l.val) (hlr : l.val < r.val)
    (hN : ((N - 1 : ℕ) : ℚ) * r.val ≤ anchor) {row : Row} (hadm : row.Admissible l.val N)
    (h : boundLE table l r b row = true) : row.bound l.val r.val ≤ b.val := by
  have hr : 0 < r.val := hl.trans hlr
  have hNl : ((N - 1 : ℕ) : ℚ) * l.val ≤ anchor :=
    le_trans (mul_le_mul_of_nonneg_left hlr.le (Nat.cast_nonneg _)) hN
  cases row with
  | site i =>
    rw [boundLE, Bool.or_eq_true_iff, NQ.le_iff, NQ.le_iff,
      val_height (index_mul_le hl.le hadm hNl)] at h
    rcases h with h | h
    · exact min_le_of_left_le h
    · exact min_le_of_right_le h
  | mono i => exact b.val_nonneg
  | pure i h' =>
    obtain ⟨hi, hh, -⟩ := hadm
    have hcap := capLE_sound htable hl h
    rw [NQ.val_div, NQ.val_nsmul, val_height (index_mul_le hl.le hi hNl), val_zero] at hcap
    have hh' : (0 : ℚ) < h' := by exact_mod_cast hh
    calc r.val * allowed (SmallScale.height l.val i) 0 l.val h' 0 0 / h'
        ≤ r.val * (h' * b.val / r.val) / h' := by gcongr
      _ = b.val := by field_simp
  | pair i j h' k =>
    obtain ⟨hij, hj, -, -, -⟩ := hadm
    have hcap := capLE_sound htable hl h
    rw [NQ.val_div, val_height (index_mul_le hl.le (hij.trans hj) hNl),
      val_height (index_mul_le hl.le hj hNl),
      inclusion_eq (index_mul_le hr.le (hij.trans hj) hN) (index_mul_le hl.le hj hNl)] at hcap
    calc r.val * allowed (SmallScale.height l.val i) (SmallScale.height l.val j) l.val h' k
          (SmallScale.inclusion l.val r.val i j)
        ≤ r.val * (b.val / r.val) := by gcongr
      _ = b.val := by field_simp

/-- The coefficient of a row splits into the positive and negative parts of the checker. -/
theorem coeff_eq (row : Row) (t : ℕ) :
    row.coeff t = (Kernel.posCoeff row t : ℤ) - Kernel.negCoeff row t := by
  cases row <;> simp only [Row.coeff, Kernel.posCoeff, Kernel.negCoeff, cond_beq,
    Nat.add_eq, Nat.succ_eq_add_one] <;> split_ifs <;> simp

/-- The scaled load of bin `t` is the positive load less the negative load. -/
theorem load_mul {s : ℝ} (hs : s ≠ 0) (t : ℕ) :
    ∀ rows : List (Row × ℕ × ℕ),
      (rows.map fun p => (p.2.1 : ℝ) / s * (p.1.coeff t : ℝ)).sum * s =
        (Kernel.posLoad t rows : ℝ) - Kernel.negLoad t rows
  | [] => by simp [Kernel.posLoad, Kernel.negLoad]
  | p :: ps => by
    rw [List.map_cons, List.sum_cons, add_mul, load_mul hs t ps, Kernel.posLoad,
      Kernel.negLoad, coeff_eq]
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    field_simp
    ring

/-- `loadsOK` tests every bin below `n`. -/
theorem loadsOK_spec {rows : List (Row × ℕ × ℕ)} {scale : ℕ} :
    ∀ {n : ℕ}, Kernel.loadsOK rows scale n = true → ∀ t < n,
      scale + Kernel.negLoad t rows ≤ Kernel.posLoad t rows
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | n + 1, h, t, ht => by
    rw [Kernel.loadsOK, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · exact loadsOK_spec h.2 t ht
    · exact h.1

/-- The scaled total of the claimed bounds is `cost`. -/
theorem cost_mul {s u : ℝ} (hs : s ≠ 0) (hu : u ≠ 0) :
    ∀ rows : List (Row × ℕ × ℕ),
      (rows.map fun p => (p.2.1 : ℝ) / s * ((p.2.2 : ℝ) / u)).sum * (s * u) = Kernel.cost rows
  | [] => by simp [Kernel.cost]
  | p :: ps => by
    rw [List.map_cons, List.sum_cons, add_mul, cost_mul hs hu ps, Kernel.cost]
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    field_simp

/-- The bins of an admissible row collect its left side. -/
theorem sum_coeff_mul (m : ℕ → ℝ) {l : ℚ} {N : ℕ} {row : Row} (h : row.Admissible l N) :
    ∑ t ∈ Finset.range N, (row.coeff t : ℝ) * m t = row.value m := by
  cases row with
  | site i =>
    have hi : i < N := h
    simp [Row.coeff, Row.value, Finset.sum_ite_eq', hi]
  | mono i =>
    have hi : i < N := by simp only [Row.Admissible] at h; omega
    have hi' : i + 1 < N := h
    simp [Row.coeff, Row.value, sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', hi, hi']
  | pure i h' =>
    have hi : i < N := h.1
    simp [Row.coeff, Row.value, Finset.sum_ite_eq', hi]
  | pair i j h' k =>
    have hi : i < N := h.1.trans h.2.1
    have hj : j < N := h.2.1
    simp [Row.coeff, Row.value, add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq',
      hi, hj]

open Kernel in
/-- A cell that passes `checkCell` with a correct rank table has positive left endpoint,
`⌈S/l⌉` bins with the last one below `S` at the right endpoint, and masses that satisfy its
rows have total at most `B`. -/
theorem checkCell_sound {table : List CapEntry} (htable : table.all entryOK = true) {c : Cell}
    (h : checkCell table c = true) :
    0 < c.left ∧ c.left < c.right ∧ binCount c.left = c.bins ∧
      ((c.bins - 1 : ℕ) : ℚ) * c.right ≤ anchor ∧ CellBound c.left c.right := by
  simp only [checkCell, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Nat.sub_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo1, hlo2⟩, hhi2⟩, hscale⟩, hunit⟩, hlr⟩, hbins⟩, hfirst⟩, hlast⟩,
    hrows⟩, hloads⟩, hcost⟩ := h
  set l := NQ.ofFrac c.lo.1 c.lo.2
  set r := NQ.ofFrac c.hi.1 c.hi.2
  have hl : l.val = c.left := NQ.val_ofFrac _ hlo2
  have hr : r.val = c.right := NQ.val_ofFrac _ hhi2
  rw [← hl, ← hr]
  rw [NQ.lt_iff] at hlr
  rw [NQ.le_iff, NQ.val_nsmul, val_anchor] at hbins
  rw [NQ.lt_iff, NQ.val_nsmul, val_anchor] at hfirst
  rw [NQ.le_iff, NQ.val_nsmul, val_anchor] at hlast
  have hl0 : 0 < l.val := by
    rw [hl, Cell.left]
    exact div_pos (by exact_mod_cast hlo1) (by exact_mod_cast hlo2)
  have hbins0 : c.bins ≠ 0 := by
    rintro h0
    rw [h0, Nat.cast_zero, zero_mul] at hbins
    norm_num [anchor] at hbins
  have hcount : binCount l.val = c.bins := by
    rw [binCount, Nat.ceil_eq_iff hbins0, lt_div_iff₀ hl0, div_le_iff₀ hl0]
    exact ⟨hfirst, hbins⟩
  refine ⟨hl0, hlr, hcount, hlast, ?_⟩
  intro m hm hhold
  have hs : (c.scale : ℝ) ≠ 0 := by exact_mod_cast hscale.ne'
  have hu : (c.unit : ℝ) ≠ 0 := by exact_mod_cast hunit.ne'
  rw [hcount]
  calc ∑ i ∈ Finset.range c.bins, m i
      ≤ (c.rows.map fun p => (p.2.1 : ℝ) / c.scale * ((p.2.2 : ℝ) / c.unit)).sum := by
        refine sum_le_of_dual c.rows c.bins (fun p => (p.2.1 : ℝ) / c.scale)
          (fun p t => (p.1.coeff t : ℝ)) (fun p => (p.2.2 : ℝ) / c.unit) m hm
          (fun p _ => by positivity) (fun p hp => ?_) (fun t ht => ?_)
        · obtain ⟨⟨-, hadm⟩, hle⟩ := hrows p hp
          have hadm := admissible_sound hfirst.le hadm
          have hb := boundLE_sound htable hl0 hlr hlast hadm hle
          rw [NQ.val_ofFrac _ hunit] at hb
          rw [sum_coeff_mul m hadm]
          calc p.1.value m ≤ (p.1.bound l.val r.val : ℝ) := hhold p.1 (by rw [hcount]; exact hadm)
            _ ≤ ((p.2.2 / c.unit : ℚ) : ℝ) := by exact_mod_cast hb
            _ = (p.2.2 : ℝ) / c.unit := by push_cast; rfl
        · have hload := loadsOK_spec hloads t ht
          have hsum := load_mul hs t c.rows
          have hpos : (0 : ℝ) < c.scale := by exact_mod_cast hscale
          have hcast : (c.scale : ℝ) + Kernel.negLoad t c.rows ≤ Kernel.posLoad t c.rows := by
            exact_mod_cast hload
          have hmul : 1 * (c.scale : ℝ) ≤
              (c.rows.map fun p => (p.2.1 : ℝ) / c.scale * (p.1.coeff t : ℝ)).sum * c.scale := by
            rw [hsum]
            linarith
          exact le_of_mul_le_mul_right hmul hpos
    _ ≤ benchmark := by
        have hsu : (0 : ℝ) < c.scale * c.unit := by positivity
        have hc := cost_mul hs hu c.rows
        have hcost' : (30 : ℝ) * Kernel.cost c.rows ≤ c.scale * c.unit := by exact_mod_cast hcost
        refine le_of_mul_le_mul_right ?_ hsu
        rw [hc, benchmark]
        push_cast
        linarith

/-- A chain that passes `chainOK` covers every point between its ends. -/
theorem chainOK_cover {finish : ℕ × ℕ} {y : ℝ}
    (hfinish : y ≤ ((finish.1 / finish.2 : ℚ) : ℝ)) :
    ∀ {start : ℕ × ℕ} {cs : List Cell}, chainOK start cs finish = true →
      ((start.1 / start.2 : ℚ) : ℝ) ≤ y → ∃ c ∈ cs, (c.left : ℝ) ≤ y ∧ y ≤ c.right
  | _, [], h, _ => by simp [chainOK] at h
  | start, [c], h, hstart => by
    rw [chainOK, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, hend⟩ := h
    rw [Bool.and_eq_true] at hend
    refine ⟨c, by simp, ?_, ?_⟩
    · rw [Cell.left, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
      exact hstart
    · rw [Cell.right, Nat.eq_of_beq_eq_true hend.1, Nat.eq_of_beq_eq_true hend.2]
      exact hfinish
  | start, c :: d :: ds, h, hstart => by
    rw [chainOK, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, hrest⟩ := h
    by_cases hy : y ≤ c.right
    · refine ⟨c, by simp, ?_, hy⟩
      rw [Cell.left, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
      exact hstart
    · rw [Cell.right, not_le] at hy
      obtain ⟨c', hc', hc'y⟩ := chainOK_cover hfinish hrest hy.le
      exact ⟨c', List.mem_cons_of_mem _ hc', hc'y⟩

end Erdos361.Certificates.SmallScale
