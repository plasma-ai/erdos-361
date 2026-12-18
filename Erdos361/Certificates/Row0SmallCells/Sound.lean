module

public import Erdos361.Certificates.Row0SmallCells.Checker
import Erdos361.Certificates.Dual
import Erdos361.Certificates.SmallScale.Sound
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Soundness of the checker of the small-scale cells from `1/250`

`checkCell_sound`: with a correct rank table, a cell that passes `checkCell` has `⌈S/l⌉ - 1`
bins, its last bin stays below `S` across the cell, and masses that satisfy its rows have total
at most `B`. The proof applies `sum_le_of_dual` with the cell's multipliers and claimed bounds;
a window row may reach past the last bin, and its left side then only grows, since the masses
are nonnegative. `chainOK_cover` finds the cell of a chain that contains a given scale.
-/

@[expose] public section

namespace Erdos361.Certificates.Row0SmallCells

open SmallScale.Kernel (val_anchor val_zero val_one val_gain val_height inclusion_eq
  conductor_val lookup_mem conductorsLE_map term_le foldl_max_le)

/-- A table entry found by `find` belongs to the table and has the keys searched for. -/
theorem find_spec {h k I lower : ℕ} {skip : Bool} {x : CapEntry} :
    ∀ {table : List CapEntry}, Kernel.find h k I lower skip table = some x →
      x ∈ table ∧ x.h = h ∧ x.k = k ∧ x.inclusion = I ∧ x.lower = lower ∧ x.skip = skip
  | [], hx => by simp [Kernel.find] at hx
  | y :: ys, hx => by
    rw [Kernel.find] at hx
    cases hb : (Nat.beq y.h h && Nat.beq y.k k && Nat.beq y.inclusion I &&
        Nat.beq y.lower lower && y.skip == skip)
    · rw [hb, Bool.cond_false] at hx
      obtain ⟨hm, hrest⟩ := find_spec hx
      exact ⟨List.mem_cons_of_mem _ hm, hrest⟩
    · rw [hb, Bool.cond_true, Option.some.injEq] at hx
      subst hx
      simp only [Bool.and_eq_true] at hb
      exact ⟨by simp, Nat.eq_of_beq_eq_true hb.1.1.1.1, Nat.eq_of_beq_eq_true hb.1.1.1.2,
        Nat.eq_of_beq_eq_true hb.1.1.2, Nat.eq_of_beq_eq_true hb.1.2, beq_iff_eq.mp hb.2⟩

/-- `wordRank` caps the inclusion count at `k` itself. -/
theorem wordRank_min (e h k I : ℕ) : wordRank e h k (min I k) = wordRank e h k I := by
  simp only [wordRank, SmallScale.rankBound_min]

/-- `capLE` with a correct table bounds `wordCap`, for a positive period. -/
theorem capLE_sound {table : List CapEntry} (htable : table.all entryOK = true) {u v y T : NQ}
    {h k I lower : ℕ} {skip : Bool} (hy : 0 < y.val)
    (hcap : Kernel.capLE table u v y h k I lower skip T = true) :
    wordCap lower skip u.val v.val y.val h k I ≤ T.val := by
  cases hx : Kernel.find h k (min I k) lower skip table with
  | none => simp [Kernel.capLE, hx] at hcap
  | some x =>
    simp only [Kernel.capLE, hx, Bool.and_eq_true] at hcap
    obtain ⟨⟨hinit, hbest⟩, hcond⟩ := hcap
    obtain ⟨hmem, rfl, rfl, hI, rfl, rfl⟩ := find_spec hx
    have hok := List.all_eq_true.mp htable x hmem
    rw [entryOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hother, hranks⟩ := hok
    rw [hranks] at hcond
    rw [NQ.le_iff] at hbest
    apply foldl_max_le
    · rw [NQ.le_iff] at hinit
      refine le_trans (le_of_eq ?_) hinit
      simp only [NQ.val, NQ.den, Nat.add_eq, Nat.succ_eq_add_one]
      push_cast
      ring
    · intro e he
      obtain ⟨he, hle⟩ := List.mem_filter.mp he
      have he0 := SmallScale.pos_of_mem_orders he
      have hc := conductor_val e
      cases hce : SmallScale.Kernel.conductor e with
      | none =>
        rw [hce, Option.map_none] at hc
        rcases Bool.or_eq_true_iff.mp (hother e he) with h1 | h1
        · rcases Bool.or_eq_true_iff.mp h1 with h1 | h1
          · simp [hce] at h1
          · simp [hle] at h1
        · rw [NQ.le_iff, NQ.val_divNat, NQ.val_ofNat, hI, wordRank_min] at h1
          simp only [wordTerm, ← hc]
          linarith
      | some c =>
        rw [hce, Option.map_some] at hc
        have h1 := conductorsLE_map _ hcond (e, c) (lookup_mem hce)
        simp only [hle, ↓reduceIte] at h1
        rw [hI, wordRank_min] at h1
        have h2 := term_le he0 h1
        simp only [wordTerm, ← hc]
        rw [← val_gain _ _ hy]
        exact h2

/-- `admissible` decides `Row.Admissible` while the bins have nonnegative heights. -/
theorem admissible_sound {l : NQ} {N : ℕ} (hN : (N : ℚ) * l.val < SmallScale.anchor)
    {row : Row} (hrow : Kernel.admissible l N row = true) : row.Admissible l.val N := by
  have hl := l.val_nonneg
  have hidx {i : ℕ} (hi : i < N) : (i : ℚ) * l.val ≤ SmallScale.anchor :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hl) hN.le
  have hfloor {p i h lower : ℕ} (hf : Kernel.floorOK p i h lower = true) : FloorOK p i h lower := by
    simp only [Kernel.floorOK, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hf
    rcases hf with hf | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exacts [Or.inl hf, Or.inr ⟨h1, h2, h3, h4⟩]
  cases row with
  | site i => simpa [Kernel.admissible, Row.Admissible] using hrow
  | mono i => simpa [Kernel.admissible, Row.Admissible] using hrow
  | pure p i h lower =>
    simp only [Kernel.admissible, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, NQ.lt_iff,
      NQ.val_nsmul, NQ.val_add, val_one] at hrow
    obtain ⟨⟨⟨⟨hp, hi⟩, hh⟩, hw⟩, hf⟩ := hrow
    rw [val_height (hidx hi)] at hw
    exact ⟨hp, hi, hh, hw, hfloor hf⟩
  | phys p i =>
    simp only [Kernel.admissible, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, NQ.lt_iff,
      NQ.val_nsmul, NQ.val_add, val_one] at hrow
    obtain ⟨⟨hp, hi⟩, hw⟩ := hrow
    rw [val_height (hidx hi)] at hw
    exact ⟨hp, hi, by exact_mod_cast hw⟩
  | pair p i j h k lower =>
    simp only [Kernel.admissible, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, NQ.lt_iff,
      NQ.val_nsmul, NQ.val_add, val_one] at hrow
    obtain ⟨⟨⟨⟨⟨⟨hp, hij⟩, hj⟩, hh⟩, hk⟩, hw⟩, hf⟩ := hrow
    rw [val_height (hidx (hij.trans hj)), val_height (hidx hj)] at hw
    exact ⟨hp, hij, hj, hh, hk, hw, hfloor hf⟩

/-- `boundLE` with a correct table bounds the right side of an admissible row. -/
theorem boundLE_sound {table : List CapEntry} (htable : table.all entryOK = true)
    {l r b : NQ} {N : ℕ} (hl : 0 < l.val) (hlr : l.val < r.val)
    (hN : (N : ℚ) * l.val < SmallScale.anchor)
    (hNr : ((N - 1 : ℕ) : ℚ) * r.val ≤ SmallScale.anchor) {row : Row}
    (hadm : row.Admissible l.val N) (h : Kernel.boundLE table l r b row = true) :
    row.bound l.val r.val ≤ b.val := by
  have hr : 0 < r.val := hl.trans hlr
  have hidx {x : ℚ} (hx : 0 ≤ x) (hNx : ((N - 1 : ℕ) : ℚ) * x ≤ SmallScale.anchor) {i : ℕ}
      (hi : i < N) : (i : ℚ) * x ≤ SmallScale.anchor :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_sub_one_of_lt hi) hx) hNx
  have hNl : ((N - 1 : ℕ) : ℚ) * l.val ≤ SmallScale.anchor := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hl.le) hN.le
    exact_mod_cast Nat.sub_le N 1
  cases row with
  | site i =>
    have hi : i < N := hadm
    have hsucc : ((Nat.succ i : ℕ) : ℚ) * l.val ≤ SmallScale.anchor :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hl.le) hN.le
    rw [Kernel.boundLE, Bool.or_eq_true_iff, NQ.le_iff, NQ.le_iff, NQ.val_tsub, val_anchor,
      NQ.val_nsmul, max_eq_left (sub_nonneg.mpr hsucc)] at h
    simp only [Row.bound]
    push_cast at h
    rcases h with h | h
    · exact min_le_of_left_le h
    · exact min_le_of_right_le h
  | mono i => exact b.val_nonneg
  | pure p i h' lower =>
    obtain ⟨hp, hi, hh, -, -⟩ := hadm
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp
    have hy : 0 < (NQ.nsmul p l).val := by rw [NQ.val_nsmul]; positivity
    have hcap := capLE_sound htable hy h
    rw [NQ.val_div, NQ.val_nsmul, NQ.val_nsmul, NQ.val_nsmul, val_height (hidx hl.le hNl hi),
      val_zero] at hcap
    have hh' : (0 : ℚ) < h' := by exact_mod_cast (by omega : 0 < h')
    simp only [Row.bound]
    calc p * r.val * wordCap lower false (SmallScale.height l.val i) 0 (p * l.val) h' 0 0 / h'
        ≤ p * r.val * (h' * b.val / (p * r.val)) / h' := by gcongr
      _ = b.val := by field_simp
  | phys p i =>
    obtain ⟨hp, hi, -⟩ := hadm
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp
    have hy : 0 < (NQ.nsmul p l).val := by rw [NQ.val_nsmul]; positivity
    have hpr : 0 < p * r.val := by positivity
    simp only [Kernel.boundLE, Bool.and_eq_true, List.all_eq_true, NQ.le_iff] at h
    obtain ⟨hcap, hphys⟩ := h
    have hcap := capLE_sound htable hy hcap
    simp only [NQ.val_div, NQ.val_nsmul, val_height (hidx hl.le hNl hi), val_zero] at hcap
    simp only [Row.bound]
    refine max_le ?_ (SmallScale.Kernel.foldl_max_le _ _ _ b.val_nonneg fun x hx => ?_)
    · calc p * r.val * wordCap 8 true (SmallScale.height l.val i) 0 (p * l.val) 8 0 0 / 8
          ≤ p * r.val * (8 * b.val / (p * r.val)) / 8 := by gcongr; push_cast at hcap ⊢; exact hcap
        _ = b.val := by field_simp
    · obtain ⟨h₁, h₂⟩ := hphys x hx
      simp only [physOrders, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [NQ.val_divNat, NQ.val_nsmul, NQ.val_tsub, NQ.val_add,
        NQ.val_ofFrac _ (by norm_num : 0 < 9), val_height (hidx hl.le hNl hi)] at h₁ h₂
      unfold physTerm
      rcases hx with rfl | rfl | rfl <;> norm_num at h₁ h₂ ⊢ <;>
        refine ⟨by linarith, le_trans ?_ h₂⟩ <;> gcongr <;> exact le_max_left _ _
  | pair p i j h' k lower =>
    obtain ⟨hp, hij, hj, -, -, -, -⟩ := hadm
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp
    have hy : 0 < (NQ.nsmul p l).val := by rw [NQ.val_nsmul]; positivity
    have hcap := capLE_sound htable hy h
    rw [NQ.val_div, NQ.val_nsmul, NQ.val_nsmul, val_height (hidx hl.le hNl (hij.trans hj)),
      val_height (hidx hl.le hNl hj),
      inclusion_eq (hidx hr.le hNr (hij.trans hj)) (hidx hl.le hNl hj)] at hcap
    simp only [Row.bound]
    calc p * r.val * wordCap lower false (SmallScale.height l.val i) (SmallScale.height l.val j)
          (p * l.val) h' k (SmallScale.inclusion l.val r.val i j)
        ≤ p * r.val * (b.val / (p * r.val)) := by gcongr
      _ = b.val := by field_simp

/-- The coefficient of a row splits into the positive and negative parts of the checker. -/
theorem coeff_eq (row : Row) (t : ℕ) :
    row.coeff t = (Kernel.posCoeff row t : ℤ) - Kernel.negCoeff row t := by
  cases row <;> simp only [Row.coeff, Kernel.posCoeff, Kernel.negCoeff, Kernel.inWindow,
    Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_eq,
    Nat.succ_eq_add_one] <;> split_ifs <;> simp_all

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

/-- The bins below `N` of a window collect at most its masses. -/
theorem window_le (m : ℕ → ℝ) (hm : ∀ t, 0 ≤ m t) (N i p : ℕ) :
    ∑ t ∈ Finset.range N, (if i ≤ t ∧ t < i + p then (1 : ℝ) else 0) * m t ≤
      ∑ z ∈ Finset.range p, m (i + z) := by
  calc ∑ t ∈ Finset.range N, (if i ≤ t ∧ t < i + p then (1 : ℝ) else 0) * m t
      = ∑ t ∈ (Finset.range N).filter (fun t => i ≤ t ∧ t < i + p), m t := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    _ ≤ ∑ t ∈ Finset.Ico i (i + p), m t :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun t ht => by
            simp only [Finset.mem_filter, Finset.mem_range] at ht
            exact Finset.mem_Ico.mpr ht.2)
          (fun t _ _ => hm t)
    _ = ∑ z ∈ Finset.range p, m (i + z) := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- The bins below `N` of an admissible row collect at most its left side. -/
theorem sum_coeff_le (m : ℕ → ℝ) (hm : ∀ t, 0 ≤ m t) {l : ℚ} {N : ℕ} {row : Row}
    (h : row.Admissible l N) :
    ∑ t ∈ Finset.range N, (row.coeff t : ℝ) * m t ≤ row.value m := by
  cases row with
  | site i =>
    have hi : i < N := h
    simp [Row.coeff, Row.value, Finset.sum_ite_eq', hi]
  | mono i =>
    have hi : i < N := by simp only [Row.Admissible] at h; omega
    have hi' : i + 1 < N := h
    simp [Row.coeff, Row.value, sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', hi, hi']
  | pure p i h' lower =>
    simp only [Row.coeff, Row.value]
    push_cast
    exact window_le m hm N i p
  | phys p i =>
    simp only [Row.coeff, Row.value]
    push_cast
    exact window_le m hm N i p
  | pair p i j h' k lower =>
    simp only [Row.coeff, Row.value]
    have hi := window_le m hm N i p
    have hj := window_le m hm N j p
    have hsplit : ∑ t ∈ Finset.range N,
        (((if i ≤ t ∧ t < i + p then (h' : ℤ) else 0) +
          (if j ≤ t ∧ t < j + p then (k : ℤ) else 0) : ℤ) : ℝ) * m t =
        h' * ∑ t ∈ Finset.range N, (if i ≤ t ∧ t < i + p then (1 : ℝ) else 0) * m t +
          k * ∑ t ∈ Finset.range N, (if j ≤ t ∧ t < j + p then (1 : ℝ) else 0) * m t := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast
      split_ifs <;> ring
    rw [hsplit]
    have hh := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) h')
    have hk := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) k)
    linarith

/-- A cell that passes `checkCell` with a correct rank table has positive left endpoint,
`⌈S/l⌉ - 1` bins with the last one below `S` at the right endpoint, and masses that satisfy its
rows have total at most `B`. -/
theorem checkCell_sound {table : List CapEntry} (htable : table.all entryOK = true) {c : Cell}
    (h : checkCell table c = true) :
    0 < c.left ∧ c.left < c.right ∧ binCount c.left = c.bins ∧
      ((c.bins - 1 : ℕ) : ℚ) * c.right ≤ SmallScale.anchor ∧ CellBound c.left c.right := by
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
  have hcount : binCount l.val = c.bins := by
    have hceil : ⌈SmallScale.anchor / l.val⌉₊ = c.bins + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), lt_div_iff₀ hl0, div_le_iff₀ hl0]
      push_cast at hbins ⊢
      exact ⟨by simpa using hfirst, hbins⟩
    rw [binCount, hceil, Nat.add_sub_cancel]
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
          have hadm := admissible_sound hfirst hadm
          have hb := boundLE_sound htable hl0 hlr hfirst hlast hadm hle
          rw [NQ.val_ofFrac _ hunit] at hb
          calc ∑ t ∈ Finset.range c.bins, (p.1.coeff t : ℝ) * m t
              ≤ p.1.value m := sum_coeff_le m hm hadm
            _ ≤ (p.1.bound l.val r.val : ℝ) := hhold p.1 (by rw [hcount]; exact hadm)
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
    _ ≤ SmallScale.benchmark := by
        have hsu : (0 : ℝ) < c.scale * c.unit := by positivity
        have hc := cost_mul hs hu c.rows
        have hcost' : (30 : ℝ) * Kernel.cost c.rows ≤ c.scale * c.unit := by exact_mod_cast hcost
        refine le_of_mul_le_mul_right ?_ hsu
        rw [hc, SmallScale.benchmark]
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

end Erdos361.Certificates.Row0SmallCells
