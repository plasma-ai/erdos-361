module

public import Erdos361.Certificates.Row24Phase.Checker
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real values at the corners of a trapezoid

A form takes the value `(c + x a + y s)/88` at the point `(a, s)`, and its value at a corner,
times `88 Q`, is the integer `Form.eval`. A point of a trapezoid is a bilinear combination of
its four corners with nonnegative weights (`Piece.exists_mix`), so a form nonnegative at the
corners is nonnegative at the point, and a cost, a form plus positive parts with nonnegative
coefficients, is at most the combination of its corner values. -/

@[expose] public section

namespace Erdos361.Certificates.Row24Phase

/-! ## Values -/

/-- The value of a form at the scale `a` and the cutoff `s`. -/
noncomputable def Form.val (f : Form) (a s : ℝ) : ℝ := (f.c + f.x * a + f.y * s) / 88

namespace Form

/-- The value of a form given by its coefficients. -/
theorem val_mk (c x y : ℤ) (a s : ℝ) : (⟨c, x, y⟩ : Form).val a s = (c + x * a + y * s) / 88 :=
  rfl

/-- The value of a sum. -/
@[simp] theorem val_add (f g : Form) (a s : ℝ) : (f.add g).val a s = f.val a s + g.val a s := by
  simp only [val, add]
  push_cast
  ring

/-- The value of a difference. -/
@[simp] theorem val_sub (f g : Form) (a s : ℝ) : (f.sub g).val a s = f.val a s - g.val a s := by
  simp only [val, sub]
  push_cast
  ring

/-- The value of a multiple. -/
@[simp] theorem val_smul (k : ℤ) (f : Form) (a s : ℝ) : (f.smul k).val a s = k * f.val a s := by
  simp only [val, smul]
  push_cast
  ring

/-- The value of a constant. -/
@[simp] theorem val_const (n : ℤ) (a s : ℝ) : (const n).val a s = n / 88 := by
  simp [val, const]

/-- The value of a multiple of the scale. -/
@[simp] theorem val_scale (n : ℤ) (a s : ℝ) : (scale n).val a s = n * a / 88 := by
  simp [val, scale]

/-- The value of the zero form. -/
@[simp] theorem val_zero (a s : ℝ) : zero.val a s = 0 := by
  simp [val, zero]

/-- Equal forms have equal values. -/
theorem eq_of_beq {f g : Form} (h : f.beq g = true) : f = g := by
  simp only [beq, Bool.and_eq_true, decide_eq_true_eq] at h
  cases f
  cases g
  simp_all

end Form

/-- The scale of a corner. -/
noncomputable def Corner.a (p : Corner) : ℝ := p.A / p.Q

/-- The cutoff of a corner. -/
noncomputable def Corner.s (p : Corner) : ℝ := p.S / p.Q

/-- The integer value of a form at a corner is `88 Q` times its value. -/
theorem Form.eval_eq (f : Form) {p : Corner} (hQ : 0 < p.Q) :
    (f.eval p : ℝ) = 88 * p.Q * f.val p.a p.s := by
  have hQ' : (p.Q : ℝ) ≠ 0 := by positivity
  simp only [eval, val, Corner.a, Corner.s]
  push_cast
  field_simp

/-- A form nonnegative in integers at a corner is nonnegative there. -/
theorem Form.val_nonneg {f : Form} {p : Corner} (hQ : 0 < p.Q) (h : 0 ≤ f.eval p) :
    0 ≤ f.val p.a p.s := by
  have h' : (0 : ℝ) ≤ f.eval p := by exact_mod_cast h
  rw [f.eval_eq hQ] at h'
  have : (0 : ℝ) < 88 * p.Q := by positivity
  exact nonneg_of_mul_nonneg_right (by linarith) this

/-! ## Costs -/

/-- The value of a cost: its base plus the positive parts with their coefficients. -/
noncomputable def costVal (cost : Form × List (ℕ × Form)) (a s : ℝ) : ℝ :=
  cost.2.foldr (fun q t => (q.1 : ℝ) * max 0 (q.2.val a s) + t) (cost.1.val a s)

/-- The integer value of a cost at a corner is `88 Q` times its value. -/
theorem costAt_eq (cost : Form × List (ℕ × Form)) {p : Corner} (hQ : 0 < p.Q) :
    (costAt cost p : ℝ) = 88 * p.Q * costVal cost p.a p.s := by
  obtain ⟨b, qs⟩ := cost
  simp only [costAt, costVal]
  induction qs with
  | nil => simp [Form.eval_eq _ hQ]
  | cons q qs ih =>
    simp only [List.foldr_cons]
    push_cast
    have hmax : max 0 (88 * (p.Q : ℝ) * q.2.val p.a p.s) = 88 * p.Q * max 0 (q.2.val p.a p.s) := by
      rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    rw [ih, Form.eval_eq _ hQ, hmax]
    ring

/-- The weighted value of the rows of a cell. -/
noncomputable def Cell.rowsVal (c : Cell) (a s : ℝ) : ℝ :=
  c.rows.foldr (fun r t => (r.2 : ℝ) * costVal (r.1.cost c) a s + t) 0

/-- The integer weighted cost of the rows at a corner is `88 Q` times its value. -/
theorem Cell.rowsCost_eq (c : Cell) {p : Corner} (hQ : 0 < p.Q) :
    (c.rowsCost p : ℝ) = 88 * p.Q * c.rowsVal p.a p.s := by
  simp only [Cell.rowsCost, Cell.rowsVal]
  induction c.rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldr_cons]
    push_cast
    rw [ih, costAt_eq _ hQ]
    ring

/-- The strip sum over the reals. -/
noncomputable def phaseVal (values : List ℕ) : List ℝ → List ℕ → ℝ
  | u :: v :: cs, i :: is => (values.getD i 0 : ℝ) * (v - u) + phaseVal values (v :: cs) is
  | _, _ => 0

/-- The integer strip sum at a corner is `88 Q` times its value. -/
theorem phaseSum_eq (values : List ℕ) {p : Corner} (hQ : 0 < p.Q) :
    ∀ (L : List Form) (is : List ℕ), (phaseSum values (L.map (·.eval p)) is : ℝ) =
      88 * p.Q * phaseVal values (L.map (·.val p.a p.s)) is
  | u :: v :: cs, i :: is => by
    have ih := phaseSum_eq values hQ (v :: cs) is
    simp only [List.map_cons] at ih ⊢
    simp only [phaseSum, phaseVal]
    push_cast
    rw [ih, Form.eval_eq _ hQ, Form.eval_eq _ hQ]
    ring
  | [], _ => by simp [phaseSum, phaseVal]
  | [_], _ => by simp [phaseSum, phaseVal]
  | _ :: _ :: _, [] => by simp [phaseSum, phaseVal]

/-- The strip sum as a sum over the strips. -/
theorem phaseVal_eq_sum (values : List ℕ) :
    ∀ (cs : List ℝ) (is : List ℕ), cs.length = is.length + 1 →
      phaseVal values cs is = ∑ k ∈ Finset.range is.length,
        (values.getD (is.getD k 0) 0 : ℝ) * (cs.getD (k + 1) 0 - cs.getD k 0)
  | u :: v :: cs, i :: is, h => by
    rw [phaseVal, phaseVal_eq_sum values (v :: cs) is (by simpa using h), List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring
  | [_], [], _ => by simp [phaseVal]
  | [], _, h => by simp at h
  | [_], _ :: _, h => by simp at h
  | _ :: _ :: _, [], h => by simp at h

/-! ## The point as a combination of corners -/

/-- A point `(a, s)` of a trapezoid: `s` interpolates the bottom and top cutoffs with the
weight `ν`, and `a` lies between the interpolated left and right scales. -/
def Piece.Mem (pc : Piece) (a s : ℝ) : Prop :=
  ∃ ν : ℝ, 0 ≤ ν ∧ ν ≤ 1 ∧
    s = (1 - ν) * (pc.Y₀ / pc.Q₀ : ℝ) + ν * (pc.Y₁ / pc.Q₁ : ℝ) ∧
    (1 - ν) * (pc.L₀ / pc.Q₀ : ℝ) + ν * (pc.L₁ / pc.Q₁ : ℝ) ≤ a ∧
    a ≤ (1 - ν) * (pc.R₀ / pc.Q₀ : ℝ) + ν * (pc.R₁ / pc.Q₁ : ℝ)

/-- Weights of the four corners of a trapezoid. -/
structure Weights where
  /-- The weight of the bottom left corner. -/
  θ₀ : ℝ
  /-- The weight of the bottom right corner. -/
  θ₁ : ℝ
  /-- The weight of the top left corner. -/
  θ₂ : ℝ
  /-- The weight of the top right corner. -/
  θ₃ : ℝ

/-- The combination of the values of `φ` at the corners. -/
noncomputable def Weights.comb (w : Weights) (pc : Piece) (φ : Corner → ℝ) : ℝ :=
  w.θ₀ * φ ⟨pc.L₀, pc.Y₀, pc.Q₀⟩ + w.θ₁ * φ ⟨pc.R₀, pc.Y₀, pc.Q₀⟩ +
    w.θ₂ * φ ⟨pc.L₁, pc.Y₁, pc.Q₁⟩ + w.θ₃ * φ ⟨pc.R₁, pc.Y₁, pc.Q₁⟩

/-- Nonnegative weights that give the point `(a, s)`: every form takes the combination of its
corner values. -/
def Piece.Mix (pc : Piece) (a s : ℝ) (w : Weights) : Prop :=
  0 ≤ w.θ₀ ∧ 0 ≤ w.θ₁ ∧ 0 ≤ w.θ₂ ∧ 0 ≤ w.θ₃ ∧
    ∀ f : Form, f.val a s = w.comb pc fun p => f.val p.a p.s

/-- A point of a trapezoid is a combination of its corners. -/
theorem Piece.exists_mix {pc : Piece} {a s : ℝ} (h : pc.Mem a s) : ∃ w, pc.Mix a s w := by
  obtain ⟨ν, hν₀, hν₁, hs, hl, hr⟩ := h
  set l := (1 - ν) * (pc.L₀ / pc.Q₀ : ℝ) + ν * (pc.L₁ / pc.Q₁ : ℝ)
  set r := (1 - ν) * (pc.R₀ / pc.Q₀ : ℝ) + ν * (pc.R₁ / pc.Q₁ : ℝ)
  -- The weight `μ` of the right side.
  obtain ⟨μ, hμ₀, hμ₁, ha⟩ : ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ a = (1 - μ) * l + μ * r := by
    rcases (hl.trans hr).lt_or_eq with hlr | hlr
    · refine ⟨(a - l) / (r - l), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith), ?_⟩
      field_simp
      ring
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  refine ⟨⟨(1 - ν) * (1 - μ), (1 - ν) * μ, ν * (1 - μ), ν * μ⟩, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, fun f => ?_⟩
  simp only [Weights.comb, Form.val, Corner.a, Corner.s, ha, hs]
  ring

namespace Piece.Mix

variable {pc : Piece} {a s : ℝ} {w : Weights}

/-- A combination of values nonnegative at the corners is nonnegative. -/
theorem comb_nonneg (hw : pc.Mix a s w) {φ : Corner → ℝ} (h : ∀ p ∈ pc.corners, 0 ≤ φ p) :
    0 ≤ w.comb pc φ := by
  obtain ⟨h₀, h₁, h₂, h₃, -⟩ := hw
  simp only [Piece.corners, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨g₀, g₁, g₂, g₃⟩ := h
  unfold Weights.comb
  have := mul_nonneg h₀ g₀
  have := mul_nonneg h₁ g₁
  have := mul_nonneg h₂ g₂
  have := mul_nonneg h₃ g₃
  linarith

/-- Combinations preserve inequalities. -/
theorem comb_le (hw : pc.Mix a s w) {φ ψ : Corner → ℝ} (h : ∀ p ∈ pc.corners, φ p ≤ ψ p) :
    w.comb pc φ ≤ w.comb pc ψ := by
  have := hw.comb_nonneg (φ := fun p => ψ p - φ p) fun p hp => sub_nonneg.mpr (h p hp)
  simp only [Weights.comb] at this ⊢
  linarith

/-- A form nonnegative at every corner is nonnegative at the point. -/
theorem nonneg (hw : pc.Mix a s w) {f : Form} (h : ∀ p ∈ pc.corners, 0 ≤ f.val p.a p.s) :
    0 ≤ f.val a s := by
  rw [hw.2.2.2.2 f]
  exact hw.comb_nonneg h

/-- A cost is at most the combination of its corner values. -/
theorem costVal_le (hw : pc.Mix a s w) (cost : Form × List (ℕ × Form)) :
    costVal cost a s ≤ w.comb pc fun p => costVal cost p.a p.s := by
  obtain ⟨b, qs⟩ := cost
  simp only [costVal]
  induction qs with
  | nil => exact (hw.2.2.2.2 b).le
  | cons q qs ih =>
    simp only [List.foldr_cons]
    have hmax : max 0 (q.2.val a s) ≤ w.comb pc fun p => max 0 (q.2.val p.a p.s) := by
      refine max_le (hw.comb_nonneg fun _ _ => le_max_left _ _) ?_
      rw [hw.2.2.2.2 q.2]
      exact hw.comb_le fun _ _ => le_max_right _ _
    have := mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg (α := ℝ) q.1)
    simp only [Weights.comb] at this ih ⊢
    linarith

/-- The weighted rows are at most the combination of their corner values. -/
theorem rowsVal_le (hw : pc.Mix a s w) (c : Cell) :
    c.rowsVal a s ≤ w.comb pc fun p => c.rowsVal p.a p.s := by
  simp only [Cell.rowsVal]
  induction c.rows with
  | nil => simp [Weights.comb]
  | cons r rs ih =>
    simp only [List.foldr_cons]
    have := mul_le_mul_of_nonneg_left (hw.costVal_le (r.1.cost c)) (Nat.cast_nonneg (α := ℝ) r.2)
    simp only [Weights.comb] at this ih ⊢
    linarith

/-- The strip sum is the combination of its corner values. -/
theorem phaseVal_eq (hw : pc.Mix a s w) (values : List ℕ) :
    ∀ (L : List Form) (is : List ℕ), phaseVal values (L.map (·.val a s)) is =
      w.comb pc fun p => phaseVal values (L.map (·.val p.a p.s)) is
  | u :: v :: cs, i :: is => by
    have ih := phaseVal_eq hw values (v :: cs) is
    simp only [List.map_cons] at ih ⊢
    simp only [phaseVal]
    rw [ih, hw.2.2.2.2 u, hw.2.2.2.2 v]
    simp only [Weights.comb]
    ring
  | [], _ => by simp [phaseVal, Weights.comb]
  | [_], _ => by simp [phaseVal, Weights.comb]
  | _ :: _ :: _, [] => by simp [phaseVal, Weights.comb]

end Piece.Mix

end Erdos361.Certificates.Row24Phase
