module

public import Erdos361.Certificates.Dual
public import Erdos361.Certificates.Row3Grid.Checker
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The physical mesh of range C of row 3: soundness

The mesh is read through the cumulative masses `G x`, the mass through the end of bin `x - 1`, so
bin `x` has mass `G (x + 1) - G x`. `rowValue` is the sum a row bounds, and `leaf_sound` turns a
checked leaf into `G size ≤ μ nlo` for every nondecreasing `G` with `G 0 = 0` that satisfies the
site rows and the rows of the leaf. `levCap_sound` bounds the mass of a prefix by `levCap` from
`LevFacts`, the inequalities of its translated Lev block. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Grid

theorem val_one : one.val = 1 := by norm_num [one, NQ.val, NQ.den]

theorem val_mu : mu.val = 3 / 55 := by norm_num [mu, NQ.val, NQ.den]

theorem val_cut : cut.val = 67 / 220 := by norm_num [cut, NQ.val, NQ.den]

theorem val_least : least.val = 1 / 25 := by norm_num [least, NQ.val, NQ.den]

theorem val_frac (n d : ℕ) : (⟨n, d⟩ : NQ).val = n / (d + 1) := by
  simp [NQ.val, NQ.den]

theorem val_sum (l : List NQ) : (sum l).val = (l.map NQ.val).sum := by
  induction l with
  | nil => simp [sum, NQ.val, NQ.den]
  | cons x rest ih => rw [sum, NQ.val_add, ih, List.map_cons, List.sum_cons]

theorem le_maxList_acc (acc : NQ) (l : List NQ) : acc.val ≤ (maxList acc l).val := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons x rest ih => exact (le_max_left _ _).trans ((NQ.val_max acc x).symm ▸ ih _)

theorem le_maxList_of_mem (acc : NQ) {l : List NQ} {x : NQ} (hx : x ∈ l) :
    x.val ≤ (maxList acc l).val := by
  induction l generalizing acc with
  | nil => simp at hx
  | cons y rest ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact (le_max_right _ _).trans ((NQ.val_max acc x).symm ▸ le_maxList_acc _ rest)
    · exact ih _ h

/-! ## The grid -/

/-- `ceilNat` is at least its argument and less than it plus one. -/
theorem ceilNat_bounds (q : NQ) :
    q.val ≤ ceilNat q ∧ (ceilNat q : ℚ) < q.val + 1 := by
  have hden : q.den = q.denPred + 1 := rfl
  have hc : ceilNat q = (q.num + q.denPred) / q.den := rfl
  have hdiv := Nat.div_add_mod (q.num + q.denPred) q.den
  have hmod := Nat.mod_lt (q.num + q.denPred) (NQ.den_pos q)
  rw [← hc] at hdiv
  have h₁ : q.num ≤ q.den * ceilNat q := by omega
  have h₂ : q.den * ceilNat q < q.num + q.den := by omega
  have hdq : (0 : ℚ) < q.den := by exact_mod_cast NQ.den_pos q
  have h₁' : (q.num : ℚ) ≤ q.den * ceilNat q := by exact_mod_cast h₁
  have h₂' : (q.den : ℚ) * ceilNat q < q.num + q.den := by exact_mod_cast h₂
  unfold NQ.val
  constructor
  · rw [div_le_iff₀ hdq]
    linarith
  · rw [← sub_lt_iff_lt_add, lt_div_iff₀ hdq]
    linarith

/-- `nlo = 1/hi`. -/
theorem val_nlo (L : Leaf) : (nlo L).val = 1 / L.hi.val := by
  rw [nlo, NQ.val_div, val_one]

/-- `nhi = 1/lo`. -/
theorem val_nhi (L : Leaf) : (nhi L).val = 1 / L.lo.val := by
  rw [nhi, NQ.val_div, val_one]

/-- The number of bins is `⌈8 (c nhi - 1)⌉` when `c nhi ≥ 1`, and `0` otherwise. -/
theorem size_bounds (L : Leaf) :
    8 * ((top L).val - 1) ≤ size L ∧ (0 < size L → (size L : ℚ) < 8 * ((top L).val - 1) + 1) := by
  obtain ⟨h₁, h₂⟩ := ceilNat_bounds (NQ.nsmul 8 (NQ.tsub (top L) one))
  rw [NQ.val_nsmul, NQ.val_tsub, val_one] at h₁ h₂
  refine ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans (by exact_mod_cast h₁),
    fun hs => ?_⟩
  rcases le_total ((top L).val - 1) 0 with h | h
  · rw [max_eq_right h] at h₂
    have : size L < 1 := by exact_mod_cast (show (size L : ℚ) < 1 by
      simpa [size] using h₂)
    omega
  · rw [max_eq_left h] at h₂
    exact_mod_cast h₂

/-- The grid point `t_x = c nhi - (size - 1 - x)/8`. -/
theorem val_point (L : Leaf) {x : ℕ} (hx : x < size L) :
    (point L x).val = (top L).val - ((size L : ℚ) - 1 - x) / 8 := by
  obtain ⟨-, h₂⟩ := size_bounds L
  have h₂ := h₂ (by omega)
  rw [show point L x = NQ.tsub (top L) ⟨size L - 1 - x, 7⟩ from rfl, NQ.val_tsub,
    val_frac (size L - 1 - x) 7, max_eq_left]
  · push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + x ≤ size L by omega)]
    ring
  · push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + x ≤ size L by omega)]
    have : (0 : ℚ) ≤ x := Nat.cast_nonneg x
    linarith

/-- A sum over `List.range n` is the sum over `Finset.range n`. -/
theorem sum_range_list (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-! ## Rows as sums of bins -/

/-- The sum that a row bounds, in the cumulative masses `G`. -/
def rowValue (G : ℕ → ℝ) : Row → ℝ
  | .site i => G (i + 1) - G i
  | .shift i => (G (i - 7) - G (i - 8)) - (G (i + 1) - G i)
  | .doubled i j p => (G (i + 1) - G (i + 1 - 8 * p)) + (G (j + 1) - G (j + 1 - 8 * p))
  | .power _ i p => G (i + 1) - G (i + 1 - 8 * p)
  | .pure _ i p => G (i + 1) - G (i + 1 - 8 * p)
  | .lev i => G (i + 1) - G 0

/-- The bins `lo, …, hi` of `range n` sum to `G (hi + 1) - G lo`. -/
theorem sum_interval (G : ℕ → ℝ) {lo hi n : ℕ} (hlo : lo ≤ hi + 1) (hn : hi < n) (q : ℕ → Bool)
    (hq : ∀ x, q x = true ↔ lo ≤ x ∧ x ≤ hi) :
    ∑ x ∈ Finset.range n, ((cond (q x) 1 0 : ℕ) : ℝ) * (G (x + 1) - G x) = G (hi + 1) - G lo := by
  have hfilter : (Finset.range n).filter (fun x => q x = true) = Finset.Ico lo (hi + 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hq]
    omega
  calc ∑ x ∈ Finset.range n, ((cond (q x) 1 0 : ℕ) : ℝ) * (G (x + 1) - G x)
      = ∑ x ∈ Finset.range n, if q x = true then G (x + 1) - G x else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        cases q x <;> simp
    _ = ∑ x ∈ Finset.Ico lo (hi + 1), (G (x + 1) - G x) := by
        rw [← Finset.sum_filter, hfilter]
    _ = G (hi + 1) - G lo := by
        rw [Finset.sum_Ico_eq_sub _ hlo, Finset.sum_range_sub, Finset.sum_range_sub]
        ring

theorem window_iff (i p x : ℕ) : window i p x = true ↔ i + 1 - 8 * p ≤ x ∧ x ≤ i := by
  simp only [window, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq]
  omega

/-- A checked row bounds its `rowValue`: the weighted bins of the row sum to it. -/
theorem rowSum_eq (L : Leaf) (G : ℕ → ℝ) {r : Row} (hr : rowOK L r = true) :
    ∑ x ∈ Finset.range (size L), (((posCoeff r x : ℕ) : ℝ) - negCoeff r x) * (G (x + 1) - G x) =
      rowValue G r := by
  have hzero : ∀ f : ℕ → ℝ, ∑ x ∈ Finset.range (size L), (((0 : ℕ) : ℝ)) * f x = 0 := by
    intro f
    simp
  cases r with
  | site i =>
    simp only [rowOK, Nat.blt_eq] at hr
    simp only [posCoeff, negCoeff, Nat.cast_zero, sub_zero, rowValue]
    exact sum_interval G (by omega) hr _ fun x => by simp [Nat.beq_eq]; omega
  | shift i =>
    simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
    simp only [posCoeff, negCoeff, sub_mul, Finset.sum_sub_distrib, rowValue]
    rw [sum_interval G (lo := i - 8) (hi := i - 8) (by omega) (by omega) _
        fun x => by simp [Nat.beq_eq]; omega,
      sum_interval G (lo := i) (hi := i) (by omega) hr.2 _ fun x => by simp [Nat.beq_eq]; omega]
    rw [show i - 8 + 1 = i - 7 by omega]
  | doubled i j p =>
    simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
    simp only [posCoeff, negCoeff, Nat.cast_zero, sub_zero, Nat.add_eq, Nat.cast_add, add_mul,
      Finset.sum_add_distrib, rowValue]
    rw [sum_interval G (by omega) hr.1.1 _ (window_iff i p),
      sum_interval G (by omega) hr.1.2 _ (window_iff j p)]
  | power h i p =>
    simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
    simp only [posCoeff, negCoeff, Nat.cast_zero, sub_zero, rowValue]
    exact sum_interval G (by omega) hr.1.2 _ (window_iff i p)
  | pure h i p =>
    simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
    simp only [posCoeff, negCoeff, Nat.cast_zero, sub_zero, rowValue]
    exact sum_interval G (by omega) hr.1.1.2 _ (window_iff i p)
  | lev i =>
    simp only [rowOK, Nat.blt_eq] at hr
    simp only [posCoeff, negCoeff, Nat.cast_zero, sub_zero, rowValue]
    exact sum_interval G (by omega) hr _ fun x => by simp [Nat.ble_eq]

/-- The sum of differences over a list. -/
theorem sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- The real value of a sum of a mapped list. -/
theorem cast_sum_map {α : Type*} (l : List α) (f : α → NQ) :
    (((sum (l.map f)).val : ℚ) : ℝ) = (l.map fun a => ((f a).val : ℝ)).sum := by
  induction l with
  | nil => simp [sum, NQ.val, NQ.den]
  | cons x rest ih => simp [sum, NQ.val_add, ih]

/-- **A checked leaf.** If the cumulative masses `G` start at `0`, do not decrease, satisfy the
site rows and the rows of the leaf, then the total mass is at most `μ nlo`. -/
theorem leaf_sound {L : Leaf} (hL : leafOK L = true) (G : ℕ → ℝ) (hG0 : G 0 = 0)
    (hmono : ∀ x < size L, G x ≤ G (x + 1))
    (hsite : ∀ x < size L, G (x + 1) - G x ≤ ((siteCap L x).val : ℝ))
    (hrow : ∀ r ∈ L.rows, rowOK L r.1 = true → rowValue G r.1 ≤ ((cap L r.1).val : ℝ)) :
    G (size L) ≤ 3 / 55 * ((nlo L).val : ℝ) := by
  simp only [leafOK, Bool.and_eq_true, List.all_eq_true, NQ.le_iff] at hL
  obtain ⟨⟨-, hok⟩, hscore⟩ := hL
  set N := size L
  let Δ (x : ℕ) : ℝ := G (x + 1) - G x
  let weight (r : Row × NQ) : ℝ := (r.2.val : ℝ)
  let coeff (r : Row × NQ) (x : ℕ) : ℝ := ((posCoeff r.1 x : ℕ) : ℝ) - negCoeff r.1 x
  let res (x : ℕ) : ℝ := ((residual L x).val : ℝ)
  -- Every bin has load at least one with its topping site row.
  have hload (x : ℕ) : 1 ≤ (L.rows.map fun r => weight r * coeff r x).sum + res x := by
    have hpos : ((loadPos L x).val : ℝ) =
        (L.rows.map fun r => weight r * ((posCoeff r.1 x : ℕ) : ℝ)).sum := by
      rw [loadPos, cast_sum_map]
      exact congrArg List.sum (List.map_congr_left fun r _ => by
        simp [weight, NQ.val_nsmul, mul_comm])
    have hneg : ((loadNeg L x).val : ℝ) =
        (L.rows.map fun r => weight r * ((negCoeff r.1 x : ℕ) : ℝ)).sum := by
      rw [loadNeg, cast_sum_map]
      exact congrArg List.sum (List.map_congr_left fun r _ => by
        simp [weight, NQ.val_nsmul, mul_comm])
    have hsplit : (L.rows.map fun r => weight r * coeff r x).sum =
        (L.rows.map fun r => weight r * ((posCoeff r.1 x : ℕ) : ℝ)).sum -
          (L.rows.map fun r => weight r * ((negCoeff r.1 x : ℕ) : ℝ)).sum := by
      rw [← sum_map_sub]
      exact congrArg List.sum (List.map_congr_left fun r _ => mul_sub _ _ _)
    have hres : ((1 : ℚ) + (loadNeg L x).val) - (loadPos L x).val ≤ (residual L x).val := by
      rw [residual, NQ.val_tsub, NQ.val_add, val_one]
      exact le_max_left _ _
    have hres' : ((1 : ℝ) + ((loadNeg L x).val : ℝ)) - ((loadPos L x).val : ℝ) ≤ res x := by
      show _ ≤ ((residual L x).val : ℝ)
      exact_mod_cast hres
    rw [hsplit, ← hpos, ← hneg]
    linarith
  have hres0 (x : ℕ) : 0 ≤ res x := by
    show (0 : ℝ) ≤ ((residual L x).val : ℝ)
    exact_mod_cast NQ.val_nonneg _
  have hw (r : Row × NQ) : 0 ≤ weight r := by
    show (0 : ℝ) ≤ (r.2.val : ℝ)
    exact_mod_cast NQ.val_nonneg _
  -- The score in real form.
  have hscoreR : (L.rows.map fun r => weight r * ((cap L r.1).val : ℝ)).sum +
      ∑ x ∈ Finset.range N, res x * ((siteCap L x).val : ℝ) ≤ 3 / 55 * ((nlo L).val : ℝ) := by
    have h : (((score L).val : ℚ) : ℝ) ≤ (((NQ.mul mu (nlo L)).val : ℚ) : ℝ) := by
      exact_mod_cast hscore
    rw [score, NQ.val_add, Rat.cast_add, cast_sum_map, cast_sum_map, sum_range_list, NQ.val_mul,
      val_mu, Rat.cast_mul] at h
    refine le_of_eq_of_le ?_ (h.trans_eq (by push_cast; ring))
    congr 1
    · exact congrArg List.sum (List.map_congr_left fun r _ => by simp [weight, NQ.val_mul])
    · exact Finset.sum_congr rfl fun x _ => by simp [res, NQ.val_mul]
  calc G N = ∑ x ∈ Finset.range N, Δ x := by rw [Finset.sum_range_sub, hG0, sub_zero]
    _ ≤ ∑ x ∈ Finset.range N, ((L.rows.map fun r => weight r * coeff r x).sum + res x) * Δ x :=
        Finset.sum_le_sum fun x hx =>
          le_mul_of_one_le_left (by linarith [hmono x (Finset.mem_range.mp hx)]) (hload x)
    _ = (L.rows.map fun r => weight r * ∑ x ∈ Finset.range N, coeff r x * Δ x).sum +
          ∑ x ∈ Finset.range N, res x * Δ x := by
        rw [← sum_load_mul]
        simp only [add_mul, Finset.sum_add_distrib]
    _ ≤ (L.rows.map fun r => weight r * ((cap L r.1).val : ℝ)).sum +
          ∑ x ∈ Finset.range N, res x * ((siteCap L x).val : ℝ) := by
        refine add_le_add (List.sum_le_sum fun r hr => ?_)
          (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
            (hsite x (Finset.mem_range.mp hx)) (hres0 x))
        refine mul_le_mul_of_nonneg_left ?_ (hw r)
        rw [show ∑ x ∈ Finset.range N, coeff r x * Δ x = rowValue G r.1 from
          rowSum_eq L G (hok r hr)]
        exact hrow r hr (hok r hr)
    _ ≤ 3 / 55 * ((nlo L).val : ℝ) := hscoreR

/-! ## The translated Lev cap -/

/-- The inequalities of the translated Lev block of a prefix through `t`, in units of the least
member, for `N ∈ [nlo, nhi]`: the mass `m` is at most `0`, or the top `b ∈ [1, t]`, the step `d`
and the parameter `j` satisfy `d j m ≤ b - 1`, and for `d j ≤ 7` either `L_{h₀} ≥ N` or a
bracket `U_H ≤ N ≤ L_{H + d}` at `H = h₀ + d i ≤ N`, with
`L_h = h - 2j + 2j b - j (j + 1) d m` and `U_h = (h - 2j) b + 2j + j (j + 1) d m`. -/
def LevFacts (t nlo nhi m : ℝ) : Prop :=
  m ≤ 0 ∨ ∃ (b : ℝ) (d j : ℕ), 1 ≤ d ∧ 1 ≤ j ∧ 1 ≤ b ∧ b ≤ t ∧ (d * j : ℝ) * m ≤ b - 1 ∧
    (d * j ≤ 7 →
      nlo ≤ (firstArity d j : ℝ) - 2 * j + 2 * j * b - j * (j + 1) * d * m ∨
      ∃ i : ℕ, ((firstArity d j + d * i : ℕ) : ℝ) ≤ nhi ∧
        (((firstArity d j + d * i : ℕ) : ℝ) - 2 * j) * b + 2 * j + j * (j + 1) * d * m ≤ nhi ∧
        nlo ≤ ((firstArity d j + d * i : ℕ) : ℝ) + d - 2 * j + 2 * j * b - j * (j + 1) * d * m)

/-- The first arity is at least `2j`. -/
theorem two_mul_le_firstArity {d : ℕ} (hd : 1 ≤ d) (j : ℕ) : 2 * j ≤ firstArity d j := by
  have h : firstArity d j = d * ((2 * j + d - 1) / d) := rfl
  have hdiv := Nat.div_add_mod (2 * j + d - 1) d
  have hmod := Nat.mod_lt (2 * j + d - 1) (show 0 < d by omega)
  omega

/-- A bound `n m ≤ a - b` gives `m ≤ max(a - b, 0)/n`. -/
theorem le_divNat_tsub {a b : NQ} {n : ℕ} (hn : 0 < n) {m : ℝ}
    (h : (n : ℝ) * m ≤ (a.val : ℝ) - b.val) : m ≤ ((NQ.divNat (NQ.tsub a b) n).val : ℝ) := by
  rw [NQ.val_divNat, NQ.val_tsub]
  push_cast
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn', mul_comm]
  exact h.trans (le_max_left _ _)

/-- The real value of a minimum. -/
theorem cast_val_min (a b : NQ) :
    (((NQ.min a b).val : ℚ) : ℝ) = min (a.val : ℝ) (b.val : ℝ) := by
  rw [NQ.val_min, Rat.cast_min]

/-- The case `L_{h₀} ≥ N`. -/
theorem le_levEntry {t nlo : NQ} {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) {m b : ℝ}
    (hbt : b ≤ t.val) (hA : (d * j : ℝ) * m ≤ b - 1)
    (hL : (nlo.val : ℝ) ≤ (firstArity d j : ℝ) - 2 * j + 2 * j * b - j * (j + 1) * d * m) :
    m ≤ ((levEntry t nlo d j).val : ℝ) := by
  rw [levEntry, cast_val_min]
  refine le_min (le_divNat_tsub (Nat.mul_pos (by omega) (by omega)) ?_)
    (le_divNat_tsub (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos j)) (by omega)) ?_)
  · rw [val_one]
    push_cast
    linarith
  · simp only [NQ.val_add, NQ.val_nsmul, NQ.val_ofNat, Nat.mul_eq]
    push_cast
    have hb : (2 * j : ℝ) * b ≤ 2 * j * t.val := by
      apply mul_le_mul_of_nonneg_left hbt
      positivity
    nlinarith

/-- The bracket `U_H ≤ N ≤ L_{H + d}`. -/
theorem le_levBracket {t nlo nhi : NQ} {d j H : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) (hH : 2 * j ≤ H)
    {m b : ℝ} (hbt : b ≤ t.val) (hA : (d * j : ℝ) * m ≤ b - 1)
    (hU : ((H : ℝ) - 2 * j) * b + 2 * j + j * (j + 1) * d * m ≤ nhi.val)
    (hL : (nlo.val : ℝ) ≤ (H : ℝ) + d - 2 * j + 2 * j * b - j * (j + 1) * d * m) :
    m ≤ ((levBracket t nlo nhi d j H).val : ℝ) := by
  have hH' : (2 * j : ℝ) ≤ H := by exact_mod_cast hH
  have hsub : ((H - 2 * j : ℕ) : ℝ) = H - 2 * j := by push_cast [Nat.cast_sub hH]; ring
  have hsub' : ((H + d - 2 * j : ℕ) : ℝ) = H + d - 2 * j := by
    push_cast [Nat.cast_sub (show 2 * j ≤ H + d by omega)]; ring
  have hsub'' : ((H + 1 - j : ℕ) : ℝ) = H + 1 - j := by
    push_cast [Nat.cast_sub (show j ≤ H + 1 by omega)]; ring
  have hD : 0 < j * (j + 1) * d := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos j)) (by omega)
  have hdj : 0 < d * j := Nat.mul_pos (by omega) (by omega)
  have hdjH : 0 < d * j * (H + 1 - j) := Nat.mul_pos hdj (by omega)
  have hHD : 0 < H * (j * (j + 1) * d) := Nat.mul_pos (by omega) hD
  rw [levBracket, cast_val_min, cast_val_min, cast_val_min]
  refine le_min (le_min (le_divNat_tsub hdj ?_) (le_divNat_tsub hD ?_))
    (le_min (le_divNat_tsub hdjH ?_) (le_divNat_tsub hHD ?_))
  · rw [val_one]
    push_cast
    linarith
  · simp only [NQ.val_add, NQ.val_nsmul, NQ.val_ofNat, Nat.mul_eq, Nat.add_eq]
    push_cast
    have hb : (2 * j : ℝ) * b ≤ 2 * j * t.val := by
      apply mul_le_mul_of_nonneg_left hbt
      positivity
    nlinarith
  · simp only [NQ.val_ofNat]
    push_cast
    rw [hsub'']
    have hprod := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ (H : ℝ) - 2 * j by linarith)
    nlinarith
  · simp only [NQ.val_add, NQ.val_nsmul, NQ.val_ofNat, Nat.mul_eq, Nat.sub_eq, Nat.add_eq]
    push_cast
    rw [hsub, hsub']
    have h₁ := mul_le_mul_of_nonneg_left hU (show (0 : ℝ) ≤ 2 * j by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ (H : ℝ) - 2 * j by linarith)
    nlinarith

/-- The steps and parameters with `d j ≤ 7` are listed. -/
theorem mem_levPairs {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) (hdj : d * j ≤ 7) :
    (d, j) ∈ levPairs := by
  have hd7 : d ≤ 7 := by nlinarith
  have hj7 : j ≤ 7 := by nlinarith
  interval_cases d <;> interval_cases j <;> first | omega | decide

/-- **The translated Lev cap** bounds the mass of a prefix with the facts of its Lev block. -/
theorem levCap_sound {t nlo nhi : NQ} {m : ℝ}
    (h : LevFacts (t.val : ℝ) (nlo.val : ℝ) (nhi.val : ℝ) m) :
    m ≤ ((levCap t nlo nhi).val : ℝ) := by
  have hcap (x : NQ) (hx : x ∈ levPairs.flatMap fun dj => levCases t nlo nhi dj.1 dj.2) :
      (x.val : ℝ) ≤ ((levCap t nlo nhi).val : ℝ) := by
    exact_mod_cast le_maxList_of_mem _ hx
  rcases h with hm | ⟨b, d, j, hd, hj, hb1, hbt, hA, hcase⟩
  · exact hm.trans (by exact_mod_cast NQ.val_nonneg _)
  by_cases hdj : d * j ≤ 7
  · have hmem : ∀ x ∈ levCases t nlo nhi d j, (x.val : ℝ) ≤ ((levCap t nlo nhi).val : ℝ) :=
      fun x hx => hcap x (List.mem_flatMap.mpr ⟨(d, j), mem_levPairs hd hj hdj, hx⟩)
    rcases hcase hdj with hL | ⟨i, hHn, hU, hL⟩
    · exact (le_levEntry hd hj hbt hA hL).trans (hmem _ List.mem_cons_self)
    · have hH := two_mul_le_firstArity hd j
      refine (le_levBracket (H := firstArity d j + d * i) hd hj (by omega) hbt hA
        (by exact_mod_cast hU)
        (by exact_mod_cast hL)).trans (hmem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨i, List.mem_range.mpr ?_, rfl⟩)))
      have hfloor : firstArity d j + d * i ≤ NQ.floorNat nhi := by
        rw [NQ.floorNat_eq]
        exact Nat.le_floor (by exact_mod_cast hHn)
      have hle : d * i ≤ NQ.floorNat nhi - firstArity d j := by omega
      have hi : i ≤ (NQ.floorNat nhi - firstArity d j) / d :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hle)
      show i < cond (Nat.ble (firstArity d j) (NQ.floorNat nhi))
        (Nat.succ ((NQ.floorNat nhi - firstArity d j) / d)) 0
      rw [show Nat.ble (firstArity d j) (NQ.floorNat nhi) = true from
        Nat.ble_eq.mpr (by omega), Bool.cond_true]
      omega
  · have h8 : (8 : ℝ) * m ≤ t.val - 1 := by
      have hdj' : (8 : ℝ) ≤ d * j := by exact_mod_cast (by omega : 8 ≤ d * j)
      rcases le_total 0 m with hm | hm
      · nlinarith
      · nlinarith
    have h8' : ((8 : ℕ) : ℝ) * m ≤ (t.val : ℝ) - (one.val : ℝ) := by
      rw [val_one]
      push_cast
      linarith
    refine (le_divNat_tsub (n := 8) (by norm_num) h8').trans ?_
    rw [levCap]
    exact_mod_cast le_maxList_acc _ _

end Erdos361.Certificates.Row3Grid
