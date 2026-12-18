module

public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! # Sparse dual checker for the small saturated quotients in Row 17 -/

@[expose] public section

namespace Erdos361.Certificates.Row17Saturated

variable {k : ℕ}


/-- The coordinates are the least scales, occupied widths, zero deficit, and cutoff. -/
abbrev Coord (k : ℕ) := Fin (2 * k + 2)

def least (i : Fin k) : Coord k := ⟨i, by omega⟩
def mass (i : Fin k) : Coord k := ⟨k + i, by omega⟩
def zero : Coord k := ⟨2 * k, by omega⟩
def cutoff : Coord k := ⟨2 * k + 1, by omega⟩

/-- An integer row with sparse coefficients and an upper right-hand bound. -/
structure Line (k : ℕ) where
  coeffs : List (Coord k × ℤ)
  bound : ℤ

def Line.coeff (row : Line k) (i : Coord k) : ℤ :=
  (row.coeffs.map fun (j, q) => if i = j then q else 0).sum

/-- Phase zero is absent. The three positive phases compare `h z` with `1-s` and `1`. -/
abbrev Phase (k : ℕ) := Fin k → Fin 4

/-- A normalized support and its eligible nonzero labels with pure hitting arities. -/
structure Context (k : ℕ) where
  order : ℕ
  target : ℕ
  support : List ℕ
  label : Fin k → ℕ
  arity : Fin k → ℕ

/-- Each selected row refers to a physical inequality or a phase comparison. -/
inductive Row (k : ℕ) where
  | zeroWidth
  | width (i : Fin k)
  | word (c : ℕ) (letters : List (Fin k))
  | lowCut (i : Fin k)
  | lowMissing (i : Fin k)
  | lowCharge (i : Fin k)
  | middleLower (i : Fin k)
  | middleUpper (i : Fin k)
  | middleMissing (i : Fin k)
  | middleCharge (i : Fin k)
  | highCut (i : Fin k)

def Row.allowed (ctx : Context k) (phase : Phase k) : Row k → Bool
  | .zeroWidth => true
  | .width i => decide (phase i ≠ 0)
  | .word c letters => decide (c ∈ ctx.support) &&
      decide ((c + (letters.map ctx.label).sum) % ctx.order = ctx.target) &&
      letters.all (fun i => decide (phase i ≠ 0))
  | .lowCut i | .lowMissing i | .lowCharge i => decide (phase i = 1)
  | .middleLower i | .middleUpper i | .middleMissing i | .middleCharge i => decide (phase i = 2)
  | .highCut i => decide (phase i = 3)

/-- The occupied late width has the same affine form throughout the cutoff interval. -/
def late (ctx : Context k) (i : Fin k) : List (Coord k × ℤ) :=
  if 3 ≤ ctx.arity i then [(cutoff, -(ctx.arity i : ℤ))] else []

/-- Constant part of the late-width charge. -/
def lateBound (ctx : Context k) (i : Fin k) : ℤ :=
  if 3 ≤ ctx.arity i then -1 else 0

/-- All rows are expressed in the box of the original variables. -/
def Row.line (ctx : Context k) : Row k → Line k
  | .zeroWidth => ⟨[(zero, 1), (cutoff, -1)], 0⟩
  | .width i => ⟨[(mass i, 1), (least i, 1), (cutoff, -1)], 0⟩
  | .word _ letters => ⟨letters.map (fun i => (least i, -2)), -1⟩
  | .lowCut i => ⟨[(least i, ctx.arity i), (cutoff, 1)], 1⟩
  | .lowMissing i => ⟨[(cutoff, 2), (least i, ctx.arity i), (zero, -2)], 1⟩
  | .lowCharge i => ⟨[(mass i, (ctx.arity i : ℤ)), (zero, -1), (least i, ctx.arity i),
      (cutoff, 1)] ++ late ctx i, 1 + lateBound ctx i⟩
  | .middleLower i => ⟨[(least i, -(ctx.arity i : ℤ)), (cutoff, -1)], -1⟩
  | .middleUpper i => ⟨[(least i, ctx.arity i)], 1⟩
  | .middleMissing i => ⟨[(least i, -(ctx.arity i : ℤ)), (zero, -2)], -1⟩
  | .middleCharge i => ⟨[(mass i, (ctx.arity i : ℤ)), (zero, -1)] ++ late ctx i, lateBound ctx i⟩
  | .highCut i => ⟨[(least i, -(ctx.arity i : ℤ))], -1⟩

/-- Fourteen times the variable part of the surplus (e(P(s)-B(s))). -/
def objective (e : ℕ) (i : Coord k) : ℤ :=
  if i = cutoff then 14 - 6 * (e : ℤ) else if i = zero then -14 else if k ≤ i.val then 14 else 0

/-- The lower and upper box endpoints scaled by six. Inactive masses vanish. -/
def lower6 (i : Coord k) : ℤ := if i = cutoff then 2 else 0

def upper6 (phase : Phase k) (i : Coord k) : ℤ :=
  if hk : k ≤ i.val ∧ i.val < 2 * k then
    if phase ⟨i.val - k, by omega⟩ = 0 then 0 else 3
  else 3

/-- The common multiplier denominator and the nonnegative integer numerators. -/
structure Cert (k : ℕ) where
  denom : ℕ
  terms : List (Row k × ℕ)

/-- The objective coefficient left after taking the selected weighted rows. -/
def residual (ctx : Context k) (cert : Cert k) (i : Coord k) : ℤ :=
  cert.denom * objective ctx.order i -
    (cert.terms.map fun (row, weight) => (weight : ℤ) * (row.line ctx).coeff i).sum

/-- A single sparse dual checks its row premises and the maximum box residual. -/
def certOK (ctx : Context k) (phase : Phase k) (cert : Cert k) : Bool :=
  decide (0 < cert.denom) && cert.terms.all (fun t => t.1.allowed ctx phase) &&
    decide (6 * ((ctx.order : ℤ) * cert.denom +
      (cert.terms.map fun (row, weight) => (weight : ℤ) * (row.line ctx).bound).sum) +
      ((List.finRange (2 * k + 2)).map fun i =>
        max (lower6 i * residual ctx cert i) (upper6 phase i * residual ctx cert i)).sum ≤ 0)

/-- Phases are indexed by their base-four digits, with the first label least significant. -/
def phaseIndex (phase : Phase k) : ℕ :=
  ((List.finRange k).map fun i => (phase i).val * 4 ^ i.val).sum

def selected (table : Array (Cert k)) (phase : Phase k) : Cert k :=
  table[(phaseIndex phase)]?.getD ⟨0, []⟩

/-- Every choice of phases has a checked certificate. -/
def TableOK (ctx : Context k) (table : Array (Cert k)) : Prop :=
  ∀ phase : Phase k, certOK ctx phase (selected table phase) = true

instance (ctx : Context k) (table : Array (Cert k)) : Decidable (TableOK ctx table) := by
  unfold TableOK
  infer_instance

end Erdos361.Certificates.Row17Saturated
