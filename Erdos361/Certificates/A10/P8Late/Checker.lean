module

public import Erdos361.Certificates.Kernel
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact duals for the late P8 donor -/

@[expose] public section

namespace Erdos361.Certificates.A10.P8Late

/-- A signed rational encoded as the difference of two nonnegative rationals. -/
structure Signed where
  /-- The positive part. -/
  pos : NQ
  /-- The negative part. -/
  neg : NQ

/-- The real interpretation of a signed rational. -/
noncomputable def Signed.real (x : Signed) : ℝ := (x.pos.val : ℝ) - x.neg.val

/-- Encode a nonnegative rational. -/
def p (n : ℕ) (d : ℕ := 1) : Signed := ⟨NQ.ofFrac n d, NQ.ofNat 0⟩

/-- Encode the negative of a nonnegative rational. -/
def m (n : ℕ) (d : ℕ := 1) : Signed := ⟨NQ.ofNat 0, NQ.ofFrac n d⟩

/-- Sum signed rationals. -/
def Signed.add (x y : Signed) : Signed := ⟨x.pos.add y.pos, x.neg.add y.neg⟩

/-- Multiply by a nonnegative rational. -/
def Signed.scale (w : NQ) (x : Signed) : Signed := ⟨w.mul x.pos, w.mul x.neg⟩

/-- Compare signed rationals by moving the negative parts across. -/
def Signed.le (x y : Signed) : Bool := NQ.le (x.pos.add y.neg) (y.pos.add x.neg)

/-- Equality of signed rationals. -/
def Signed.eq (x y : Signed) : Bool := x.le y && y.le x

/-- A line has three variable coefficients and a constant or right-hand bound. -/
abbrev Line := Fin 4 → Signed

/-- The seven physical inequalities for the least scale, greatest scale, and donor mass. -/
def rows : Fin 7 → Line := ![
  ![m 1, p 0, p 0, m 27 308],
  ![p 1, p 0, p 0, p 13 140],
  ![m 1 2, p 0, m 1, m 3 56],
  ![p 1, m 1, p 1, p 0],
  ![p 2, p 1, p 0, p 2 7],
  ![p 2, p 8, p 2, p 1],
  ![m 9, m 2, p 2, m 1]]

/-- The two alternatives for the initial fragment, including the donor mass. -/
def fragment : Fin 2 → Line := ![![p 0, p 0, p 1, p 0], ![p 0, m 7, m 1, p 5 7]]

/-- The two separate band widths and the two centered radii, together with zero. -/
def bands : Fin 5 → Line := ![
  ![p 0, p 0, p 0, p 0], ![p 5, m 4, m 4, p 0],
  ![p 6, p 2, m 2, m 5 7], ![p 25 2, p 4, m 4, m 3 2],
  ![m 3 2, m 6, m 2, p 11 14]]

/-- An affine term in the envelope for the total prefix mass. -/
def objective (i : Fin 2) (j : Fin 5) : Line := fun k => (fragment i k).add (bands j k)

/-- One nonnegative multiplier on a physical row. -/
structure Term where
  /-- Physical row index. -/
  index : Fin 7
  /-- Its multiplier. -/
  weight : NQ

/-- Add the weighted coefficients and bounds of the selected physical rows. -/
def weighted : List Term → Line
  | [] => fun _ => p 0
  | t :: ts => fun k => (Signed.scale t.weight (rows t.index k)).add (weighted ts k)

/-- Check equality of the three loads and bound the weighted cost plus the objective constant. -/
def dualOK (i : Fin 2) (j : Fin 5) (ts : List Term) : Bool :=
  let f := weighted ts
  let g := objective i j
  (f 0).eq (g 0) && (f 1).eq (g 1) && (f 2).eq (g 2) && ((f 3).add (g 3)).le (p 4 77)

/-- Check each of the ten pairs of objective choices. -/
def tableOK (table : Fin 2 → Fin 5 → List Term) : Bool :=
  (List.finRange 2).all fun i => (List.finRange 5).all fun j => dualOK i j (table i j)

@[simp] private theorem real_p (n d : ℕ) (hd : 0 < d) : (p n d).real = (n : ℝ) / d := by
  simp [p, Signed.real, NQ.val_ofFrac _ hd, NQ.val_ofNat]

@[simp] private theorem real_m (n d : ℕ) (hd : 0 < d) : (m n d).real = -(n : ℝ) / d := by
  simp [m, Signed.real, NQ.val_ofFrac _ hd, NQ.val_ofNat, neg_div]

@[simp] private theorem real_add (x y : Signed) : (x.add y).real = x.real + y.real := by
  simp only [Signed.add, Signed.real, NQ.val_add, Rat.cast_add]
  ring

@[simp] private theorem real_scale (w : NQ) (x : Signed) :
    (x.scale w).real = (w.val : ℝ) * x.real := by
  simp only [Signed.scale, Signed.real, NQ.val_mul, Rat.cast_mul]
  ring

private theorem real_le {x y : Signed} (h : x.le y = true) : x.real ≤ y.real := by
  have hq := (NQ.le_iff _ _).mp h
  simp only [NQ.val_add] at hq
  have hr := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hr
  unfold Signed.real
  linarith

private theorem real_eq {x y : Signed} (h : x.eq y = true) : x.real = y.real :=
  le_antisymm (real_le (Bool.and_eq_true_iff.mp h).1) (real_le (Bool.and_eq_true_iff.mp h).2)

/-- Evaluate the variable part of a line. -/
noncomputable def eval (f : Line) (a b l : ℝ) : ℝ :=
  (f 0).real * a + (f 1).real * b + (f 2).real * l

/-- The seven physical inequalities required by the certificate. -/
def RowsHold (a b l : ℝ) : Prop :=
  ∀ j, eval (rows j) a b l ≤ (rows j 3).real

private theorem weighted_le {a b l : ℝ} (h : RowsHold a b l) (ts : List Term) :
    eval (weighted ts) a b l ≤ (weighted ts 3).real := by
  induction ts with
  | nil => norm_num [weighted, eval]
  | cons t ts ih =>
    have hw : (0 : ℝ) ≤ t.weight.val := by exact_mod_cast NQ.val_nonneg t.weight
    have hrow := mul_le_mul_of_nonneg_left (h t.index) hw
    simp only [weighted, eval, real_add, real_scale] at hrow ⊢
    unfold eval at ih
    linarith

/-- The checked table bounds every affine term on the physical polytope. -/
theorem table_sound {table : Fin 2 → Fin 5 → List Term} (hcheck : tableOK table = true)
    {a b l : ℝ} (hrows : RowsHold a b l) (i : Fin 2) (j : Fin 5) :
    eval (objective i j) a b l + (objective i j 3).real ≤ 4 / 77 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hcheck i (by simp)) j (by simp)
  simp only [dualOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have hload := weighted_le hrows (table i j)
  unfold eval at hload ⊢
  rw [real_eq h0, real_eq h1, real_eq h2] at hload
  have hcost := real_le h3
  norm_num only [real_add, real_p, Nat.ofNat_pos] at hcost
  linarith

/-- Write the physical hypotheses as concrete real inequalities. -/
theorem rowsHold {a b l : ℝ} (ha₀ : 27 / 308 ≤ a) (ha₁ : a ≤ 13 / 140)
    (hl : 3 / 56 - a / 2 ≤ l) (hb₀ : a + l ≤ b) (hb₁ : b ≤ 2 / 7 - 2 * a)
    (h10 : 8 * b + 2 * a + 2 * l ≤ 1) (h11 : 1 ≤ 9 * a + 2 * b - 2 * l) :
    RowsHold a b l := by
  intro j
  fin_cases j <;> norm_num [rows, eval] <;> linarith

/-- The affine terms are precisely the donor, initial fragment, and band choices. -/
theorem envelope_le {table : Fin 2 → Fin 5 → List Term} (hcheck : tableOK table = true)
    {a b l : ℝ} (hrows : RowsHold a b l) :
    l + max 0 (1 - 2 / 7 - 7 * b - 2 * l) +
      max 0 (max (5 * a - 4 * b - 4 * l) (max (2 / 7 - 1 + 6 * a + 2 * b - 2 * l)
        (max (-3 / 2 + 25 / 2 * a + 4 * b - 4 * l) (1 / 2 + 2 / 7 - 3 / 2 * a - 6 * b - 2 * l)))) ≤
      4 / 77 := by
  have h := table_sound hcheck hrows
  let f := 1 - 2 / 7 - 7 * b - 2 * l
  let w := max 0 (max (5 * a - 4 * b - 4 * l) (max (2 / 7 - 1 + 6 * a + 2 * b - 2 * l)
    (max (-3 / 2 + 25 / 2 * a + 4 * b - 4 * l) (1 / 2 + 2 / 7 - 3 / 2 * a - 6 * b - 2 * l))))
  have h₀ : w ≤ 4 / 77 - l := by
    dsimp only [w]
    simp only [max_le_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := h 0 0; norm_num [eval, objective, fragment, bands] at this; linarith
    · have := h 0 1; norm_num [eval, objective, fragment, bands] at this; linarith
    · have := h 0 2; norm_num [eval, objective, fragment, bands] at this; linarith
    · have := h 0 3; norm_num [eval, objective, fragment, bands] at this; linarith
    · have := h 0 4; norm_num [eval, objective, fragment, bands] at this; linarith
  have h₁ : w ≤ 4 / 77 - l - f := by
    dsimp only [w, f]
    simp only [max_le_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := h 1 0; norm_num [eval, objective, fragment, bands] at this; linarith
    · have := h 1 1; norm_num [eval, objective, fragment, bands] at this; linarith
    · have := h 1 2; norm_num [eval, objective, fragment, bands] at this; linarith
    · have := h 1 3; norm_num [eval, objective, fragment, bands] at this; linarith
    · have := h 1 4; norm_num [eval, objective, fragment, bands] at this; linarith
  have : max 0 f ≤ 4 / 77 - l - w := max_le (by linarith) (by linarith)
  change l + max 0 f + w ≤ _
  linarith

end Erdos361.Certificates.A10.P8Late
