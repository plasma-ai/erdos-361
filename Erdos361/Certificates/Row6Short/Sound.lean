module

public import Erdos361.Certificates.Row6Short.Checker
public import Erdos361.Certificates.Row6Short.Rows
import Erdos361.Certificates.Dual
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of the row 6 short-period cells

Write `Y = θ lo + (1 - θ) hi` on a cell. Every right side is convex in `Y`: the Lev bound
`L(t, C)`, set to zero for `t ≤ 0`, is the largest of the affine terms `(2t - C/(i+1))/(i+2)`
and zero, the site bound is `max 0 t`, and the pair bound is linear. So the weighted cost at `Y`
is at most the checked costs at the ends, and the pair budgets hold at `Y`. The dual loads then
bound `P(37/84)` by the cost. -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row6Short

open T7 (levBound levPrefix)

/-- The Lev bound for `t > 0`, and zero otherwise. -/
noncomputable def levZero (t C : ℝ) : ℝ := if 0 < t then levBound t C else 0

/-- The prefix bound `G(t)` for `t > 0`, and zero otherwise. -/
noncomputable def prefixZero (t : ℝ) : ℝ :=
  max (max (levZero t 1) (max 0 t / 16))
    (max (levZero t (5 / 42) / 8) (max (levZero t (19 / 84) / 9) (levZero t 0 / 13)))

/-- The right side of a row at the real scale `Y`. -/
noncomputable def rowRhs (Y : ℝ) : Row → ℝ
  | .lev j => prefixZero (37 / 84 - j * Y)
  | .site j => max 0 (37 / 84 - j * Y)
  | .pair p _ _ => p * Y / 2

/-- The value of a row at the grid values `m`. -/
noncomputable def rowValue (m : ℕ → ℝ) (r : Row) : ℝ :=
  (r.plus.map m).sum - (r.minus.map m).sum

/-! ### Convexity -/

/-- Every Lev term is at most the truncated Lev bound. -/
private theorem levTerm_le_levZero {C : ℝ} (hC : 0 ≤ C) (t : ℝ) (i : ℕ) :
    (2 * t - C / (i + 1)) / (i + 2) ≤ levZero t C := by
  unfold levZero
  split_ifs with ht
  · exact T7.levTerm_le_levBound ht hC i
  · have hq : 0 ≤ C / (i + 1) := by positivity
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [not_lt.mp ht])

private theorem levZero_nonneg {C : ℝ} (hC : 0 ≤ C) (t : ℝ) : 0 ≤ levZero t C := by
  unfold levZero
  split_ifs with ht
  · exact (T7.levBound_pos_le ht hC).1.le
  · exact le_rfl

/-- The truncated Lev bound is convex. -/
private theorem levZero_convex {C θ x y : ℝ} (hC : 0 ≤ C) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    levZero (θ * x + (1 - θ) * y) C ≤ θ * levZero x C + (1 - θ) * levZero y C := by
  by_cases hz : 0 < θ * x + (1 - θ) * y
  · set k := ⌊C / (θ * x + (1 - θ) * y)⌋₊
    have hx := mul_le_mul_of_nonneg_left (levTerm_le_levZero hC x k) hθ₀
    have hy := mul_le_mul_of_nonneg_left (levTerm_le_levZero hC y k) (sub_nonneg.mpr hθ₁)
    have heq : levZero (θ * x + (1 - θ) * y) C =
        θ * ((2 * x - C / (k + 1)) / (k + 2)) + (1 - θ) * ((2 * y - C / (k + 1)) / (k + 2)) := by
      simp only [levZero, hz, ↓reduceIte, levBound]
      field_simp
      ring
    linarith
  · have h0 : levZero (θ * x + (1 - θ) * y) C = 0 := by simp only [levZero, hz, ↓reduceIte]
    have hx := mul_nonneg hθ₀ (levZero_nonneg hC x)
    have hy := mul_nonneg (sub_nonneg.mpr hθ₁) (levZero_nonneg hC y)
    rw [h0]
    linarith

/-- A maximum of convex terms is convex. -/
theorem max_convex {θ a b a₁ b₁ a₂ b₂ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ha : a ≤ θ * a₁ + (1 - θ) * a₂) (hb : b ≤ θ * b₁ + (1 - θ) * b₂) :
    max a b ≤ θ * max a₁ b₁ + (1 - θ) * max a₂ b₂ := by
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left a₁ b₁) hθ₀
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right a₁ b₁) hθ₀
  have h₃ := mul_le_mul_of_nonneg_left (le_max_left a₂ b₂) (sub_nonneg.mpr hθ₁)
  have h₄ := mul_le_mul_of_nonneg_left (le_max_right a₂ b₂) (sub_nonneg.mpr hθ₁)
  exact max_le (by linarith) (by linarith)

/-- A convex term divided by a positive constant is convex. -/
private theorem div_convex {θ a a₁ a₂ c : ℝ} (hc : 0 < c) (ha : a ≤ θ * a₁ + (1 - θ) * a₂) :
    a / c ≤ θ * (a₁ / c) + (1 - θ) * (a₂ / c) := by
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right ha hc.le

/-- The positive part is convex. -/
theorem pos_convex {θ x y : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    max 0 (θ * x + (1 - θ) * y) ≤ θ * max 0 x + (1 - θ) * max 0 y :=
  max_convex hθ₀ hθ₁ (by linarith) le_rfl

/-- The prefix bound is convex. -/
theorem prefixZero_convex {θ x y : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    prefixZero (θ * x + (1 - θ) * y) ≤ θ * prefixZero x + (1 - θ) * prefixZero y := by
  have hL {C : ℝ} (hC : 0 ≤ C) := levZero_convex (x := x) (y := y) hC hθ₀ hθ₁
  exact max_convex hθ₀ hθ₁
    (max_convex hθ₀ hθ₁ (hL zero_le_one) (div_convex (by norm_num) (pos_convex hθ₀ hθ₁)))
    (max_convex hθ₀ hθ₁ (div_convex (by norm_num) (hL (by norm_num)))
      (max_convex hθ₀ hθ₁ (div_convex (by norm_num) (hL (by norm_num)))
        (div_convex (by norm_num) (hL le_rfl))))

/-- The prefix bound is nonnegative. -/
theorem prefixZero_nonneg (t : ℝ) : 0 ≤ prefixZero t :=
  le_max_of_le_left (le_max_of_le_left (levZero_nonneg zero_le_one t))

/-- The prefix bound is the Lev prefix at positive arguments. -/
theorem prefixZero_eq {t : ℝ} (ht : 0 < t) :
    prefixZero t = levPrefix (5 / 42) (19 / 84) 0 t := by
  have h₀ : levBound t 0 = t := by simp [levBound]
  simp only [prefixZero, levZero, ht, ↓reduceIte, max_eq_right ht.le, levPrefix, h₀]

/-- The prefix bound vanishes at nonpositive arguments. -/
theorem prefixZero_of_nonpos {t : ℝ} (ht : t ≤ 0) : prefixZero t = 0 := by
  simp [prefixZero, levZero, not_lt.mpr ht, max_eq_left ht]

/-- Each right side is convex in the scale. -/
private theorem rowRhs_convex {θ a b : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (r : Row) :
    rowRhs (θ * a + (1 - θ) * b) r ≤ θ * rowRhs a r + (1 - θ) * rowRhs b r := by
  cases r with
  | lev j =>
    simp only [rowRhs]
    rw [show 37 / 84 - j * (θ * a + (1 - θ) * b) =
      θ * (37 / 84 - j * a) + (1 - θ) * (37 / 84 - j * b) by ring]
    exact prefixZero_convex hθ₀ hθ₁
  | site j =>
    simp only [rowRhs]
    rw [show 37 / 84 - j * (θ * a + (1 - θ) * b) =
      θ * (37 / 84 - j * a) + (1 - θ) * (37 / 84 - j * b) by ring]
    exact pos_convex hθ₀ hθ₁
  | pair p i k =>
    simp only [rowRhs]
    exact le_of_eq (by ring)

/-! ### Exact evaluation -/

private theorem natFloor_cast {q : ℚ} (hq : 0 ≤ q) : ⌊(q : ℝ)⌋₊ = ⌊q⌋₊ := by
  rw [Nat.floor_eq_iff (by exact_mod_cast hq)]
  exact ⟨by exact_mod_cast Nat.floor_le hq, by exact_mod_cast Nat.lt_floor_add_one q⟩

/-- Truncated subtraction is the positive part of the difference. -/
theorem cast_tsub (a b : NQ) : ((NQ.tsub a b).val : ℝ) = max 0 ((a.val : ℝ) - b.val) := by
  rw [NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero, max_comm]

/-- A checker rational is nonnegative. -/
theorem cast_nonneg (q : NQ) : (0 : ℝ) ≤ q.val := by exact_mod_cast q.val_nonneg

/-- The cutoff is `37/84`. -/
theorem cutoff_val : (cutoff.val : ℝ) = 37 / 84 := by norm_num [cutoff, NQ.val, NQ.den]

/-- The bound is `3/28`. -/
theorem bound_val : (bound.val : ℝ) = 3 / 28 := by norm_num [bound, NQ.val, NQ.den]

private theorem cast_gridPoint (Y : NQ) (j : ℕ) :
    ((gridPoint Y j).val : ℝ) = max 0 (37 / 84 - j * (Y.val : ℝ)) := by
  rw [gridPoint, cast_tsub, cutoff_val, NQ.val_nsmul]
  push_cast
  rfl

/-- The checker's Lev bound is the truncated Lev bound. -/
private theorem cast_levQ (t C : NQ) : ((levQ t C).val : ℝ) = levZero (t.val : ℝ) (C.val : ℝ) := by
  set k := NQ.floorNat (NQ.div C t) with hk
  have hval : ((levQ t C).val : ℝ) = max 0 (2 * (t.val : ℝ) - C.val / (k + 1)) / (k + 2) := by
    show (((NQ.divNat (NQ.tsub (NQ.nsmul 2 t) (NQ.divNat C (Nat.succ k)))
      (Nat.succ (Nat.succ k))).val : ℚ) : ℝ) = _
    rw [NQ.val_divNat, Rat.cast_div, cast_tsub, NQ.val_nsmul, NQ.val_divNat]
    push_cast
    ring_nf
  have hC := cast_nonneg C
  rw [hval, levZero]
  split_ifs with ht
  · have htq : (0 : ℚ) < t.val := by exact_mod_cast ht
    have hfloor : ⌊(C.val : ℝ) / t.val⌋₊ = k := by
      rw [hk, NQ.floorNat_eq, NQ.val_div, ← natFloor_cast (div_nonneg C.val_nonneg htq.le)]
      push_cast
      rfl
    obtain ⟨-, hlt⟩ := T7.levBound_index ht hC
    rw [hfloor] at hlt
    have hq : (C.val : ℝ) / (k + 1) < t.val := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    rw [levBound, hfloor, max_eq_right (by linarith)]
  · have ht0 : (t.val : ℝ) = 0 := le_antisymm (not_lt.mp ht) (cast_nonneg t)
    have hq : 0 ≤ (C.val : ℝ) / (k + 1) := by positivity
    rw [ht0, max_eq_left (by linarith), zero_div]

/-- The checker's prefix bound is the truncated prefix bound. -/
theorem cast_prefixQ (t : NQ) : ((prefixQ t).val : ℝ) = prefixZero (t.val : ℝ) := by
  have h₀ : ((NQ.ofNat 0).val : ℝ) = 0 := by simp [NQ.val_ofNat]
  have h₁ : ((NQ.ofNat 1).val : ℝ) = 1 := by simp [NQ.val_ofNat]
  have h₅ : (((⟨5, 41⟩ : NQ)).val : ℝ) = 5 / 42 := by norm_num [NQ.val, NQ.den]
  have h₁₉ : (((⟨19, 83⟩ : NQ)).val : ℝ) = 19 / 84 := by norm_num [NQ.val, NQ.den]
  simp only [prefixQ, NQ.val_max, NQ.val_divNat, Rat.cast_max, Rat.cast_div, Rat.cast_natCast,
    cast_levQ, h₀, h₁, h₅, h₁₉, prefixZero, max_eq_right (cast_nonneg t)]
  norm_num

/-- The prefix bound only sees the positive part. -/
theorem prefixZero_max (t : ℝ) : prefixZero (max 0 t) = prefixZero t := by
  rcases le_total t 0 with ht | ht
  · rw [max_eq_left ht, prefixZero_of_nonpos le_rfl, prefixZero_of_nonpos ht]
  · rw [max_eq_right ht]

private theorem cast_rhs (Y : NQ) (r : Row) : ((rhs Y r).val : ℝ) = rowRhs (Y.val : ℝ) r := by
  cases r with
  | lev j => rw [rhs, rowRhs, cast_prefixQ, cast_gridPoint, prefixZero_max]
  | site j => rw [rhs, rowRhs, cast_gridPoint]
  | pair p i k =>
    rw [rhs, rowRhs, NQ.val_divNat, NQ.val_nsmul]
    push_cast
    ring

private theorem cast_sum (f : WeightedRow → NQ) (rows : List WeightedRow) :
    ((sum f rows).val : ℝ) = (rows.map fun r => ((f r).val : ℝ)).sum := by
  induction rows with
  | nil => simp [sum, NQ.val_ofNat]
  | cons r rows ih => simp [sum, NQ.val_add, ih]

private theorem cast_cost (Y : NQ) (rows : List WeightedRow) :
    ((cost Y rows).val : ℝ) = (rows.map fun r => (r.2.val : ℝ) * rowRhs (Y.val : ℝ) r.1).sum := by
  rw [cost, cast_sum]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  obtain ⟨r, w⟩ := r
  simp [NQ.val_mul, cast_rhs]

private theorem cast_load (indices : Row → List ℕ) (rows : List WeightedRow) (j : ℕ) :
    ((load indices rows j).val : ℝ) =
      (rows.map fun r => (r.2.val : ℝ) * ((indices r.1).count j : ℝ)).sum := by
  rw [load, cast_sum]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  obtain ⟨r, w⟩ := r
  simp [NQ.val_nsmul, mul_comm]

/-! ### The dual -/

/-- A list sum of grid values is the sum of the counts against the values below `N`, when the
values vanish from `N` on. -/
theorem sum_map_eq_count (L : List ℕ) {N : ℕ} {m : ℕ → ℝ} (hm : ∀ x, N ≤ x → m x = 0) :
    (L.map m).sum = ∑ j ∈ Finset.range N, (L.count j : ℝ) * m j := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : m a = ∑ j ∈ Finset.range N, (if a = j then (1 : ℝ) else 0) * m j := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with h
      · rfl
      · exact hm a (not_lt.mp h)
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih, ha, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : a = j
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte]
      push_cast
      ring
    · simp [h]

/-- **The dual of a cell.** Rows that hold at the grid values, with load at least one at index
zero and nonnegative elsewhere, bound the value at index zero by their weighted right sides. -/
private theorem value_le_cost (rows : List WeightedRow) (N : ℕ) (m : ℕ → ℝ) (R : Row → ℝ)
    (hm : ∀ j, 0 ≤ m j) (hzero : ∀ x, N + 1 ≤ x → m x = 0)
    (hrow : ∀ r ∈ rows, rowValue m r.1 ≤ R r.1)
    (hload : ∀ j < N + 1, (if j = 0 then (1 : ℝ) else 0) ≤
      (rows.map fun r => (r.2.val : ℝ) * ((r.1.plus.count j : ℝ) - (r.1.minus.count j : ℝ))).sum) :
    m 0 ≤ (rows.map fun r => (r.2.val : ℝ) * R r.1).sum := by
  have hsum := sum_load_mul_finset rows (Finset.range (N + 1)) (fun r => (r.2.val : ℝ))
    (fun r j => (r.1.plus.count j : ℝ) - (r.1.minus.count j : ℝ)) m
  have hvalue (r : Row) : ∑ j ∈ Finset.range (N + 1),
      ((r.plus.count j : ℝ) - (r.minus.count j : ℝ)) * m j = rowValue m r := by
    rw [rowValue, sum_map_eq_count _ hzero, sum_map_eq_count _ hzero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
  simp only [hvalue] at hsum
  have hlow : m 0 ≤ ∑ j ∈ Finset.range (N + 1), (rows.map fun r => (r.2.val : ℝ) *
      ((r.1.plus.count j : ℝ) - (r.1.minus.count j : ℝ))).sum * m j := by
    calc m 0 = ∑ j ∈ Finset.range (N + 1), (if j = 0 then (1 : ℝ) else 0) * m j := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hload j (Finset.mem_range.mp hj)) (hm j)
  refine hlow.trans (hsum.le.trans (List.sum_le_sum fun r hr => ?_))
  exact mul_le_mul_of_nonneg_left (hrow r hr) (cast_nonneg r.2)

private theorem sum_map_mul_sub (rows : List WeightedRow) (f g : Row → ℝ) :
    (rows.map fun r => (r.2.val : ℝ) * (f r.1 - g r.1)).sum =
      (rows.map fun r => (r.2.val : ℝ) * f r.1).sum -
        (rows.map fun r => (r.2.val : ℝ) * g r.1).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- The weighted right sides are convex in the scale. -/
private theorem cost_convex (rows : List WeightedRow) {θ a b : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (rows.map fun r => (r.2.val : ℝ) * rowRhs (θ * a + (1 - θ) * b) r.1).sum ≤
      θ * (rows.map fun r => (r.2.val : ℝ) * rowRhs a r.1).sum +
        (1 - θ) * (rows.map fun r => (r.2.val : ℝ) * rowRhs b r.1).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    have h := mul_le_mul_of_nonneg_left (rowRhs_convex hθ₀ hθ₁ (a := a) (b := b) r.1)
      (cast_nonneg r.2)
    simp only [List.map_cons, List.sum_cons]
    nlinarith

/-! ### The rows at the scale -/

/-- A checked pair budget at both ends holds at every scale between them. -/
private theorem budget_between {lo hi : NQ} {p i k : ℕ} {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hlo : budgetOK lo p i k = true) (hhi : budgetOK hi p i k = true) :
    max 0 (37 / 84 - i * (θ * lo.val + (1 - θ) * hi.val)) +
        max 0 (37 / 84 - k * (θ * lo.val + (1 - θ) * hi.val)) ≤
      min ((1 + p * (θ * lo.val + (1 - θ) * hi.val)) / 2)
        (37 / 84 + 3 * (p * (θ * (lo.val : ℝ) + (1 - θ) * hi.val)) / 2) := by
  have hend (Y : NQ) (h : budgetOK Y p i k = true) :
      max 0 (37 / 84 - i * (Y.val : ℝ)) + max 0 (37 / 84 - k * (Y.val : ℝ)) ≤
        min ((1 + p * (Y.val : ℝ)) / 2) (37 / 84 + 3 * (p * (Y.val : ℝ)) / 2) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp h)
    simp only [NQ.val_add, NQ.val_min, NQ.val_divNat, NQ.val_nsmul, NQ.val_ofNat, Rat.cast_add,
      Rat.cast_min, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Nat.mul_eq] at h'
    rw [← cast_gridPoint, ← cast_gridPoint, cutoff_val] at *
    push_cast at h'
    convert h' using 2
    ring
  have hl := hend lo hlo
  have hh := hend hi hhi
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hi' := pos_convex (x := 37 / 84 - i * (lo.val : ℝ)) (y := 37 / 84 - i * (hi.val : ℝ)) hθ₀ hθ₁
  have hk' := pos_convex (x := 37 / 84 - k * (lo.val : ℝ)) (y := 37 / 84 - k * (hi.val : ℝ)) hθ₀ hθ₁
  rw [show θ * (37 / 84 - i * (lo.val : ℝ)) + (1 - θ) * (37 / 84 - i * hi.val) =
    37 / 84 - i * (θ * lo.val + (1 - θ) * hi.val) by ring] at hi'
  rw [show θ * (37 / 84 - k * (lo.val : ℝ)) + (1 - θ) * (37 / 84 - k * hi.val) =
    37 / 84 - k * (θ * lo.val + (1 - θ) * hi.val) by ring] at hk'
  have hl₁ := mul_le_mul_of_nonneg_left (hl.trans (min_le_left _ _)) hθ₀
  have hl₂ := mul_le_mul_of_nonneg_left (hl.trans (min_le_right _ _)) hθ₀
  have hh₁ := mul_le_mul_of_nonneg_left (hh.trans (min_le_left _ _)) hθ'
  have hh₂ := mul_le_mul_of_nonneg_left (hh.trans (min_le_right _ _)) hθ'
  exact le_min (by nlinarith) (by nlinarith)

/-- **Soundness of a cell.** If a cell passes, then at every scale `Y` of the cell the rows bound
`P(37/84)` by `3/28`. -/
theorem cellOK_sound {c : Cell} (hc : cellOK c = true) {Y : ℝ} (hlo : (c.lo.val : ℝ) ≤ Y)
    (hhi : Y ≤ c.hi.val) {P : ℝ → ℝ} (h : ShortRows Y P) : P (37 / 84) ≤ 3 / 28 := by
  simp only [cellOK, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hlt, hgrid⟩, hrows⟩, hloads⟩, hcostLo⟩, hcostHi⟩ := hc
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
  have hcl := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hcostLo)
  have hch := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hcostHi)
  rw [cast_cost, bound_val] at hcl hch
  have h₁ := mul_le_mul_of_nonneg_left hcl hθ₀
  have h₂ := mul_le_mul_of_nonneg_left hch (sub_nonneg.mpr hθ₁)
  have hm0 : m 0 = P (37 / 84) := by simp [m]
  nlinarith

end Erdos361.Certificates.Row6Short
