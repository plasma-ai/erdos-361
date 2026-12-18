module

public import Erdos361.Certificates.MovingCells.Checker
public import Mathlib.Data.Rat.Cast.Order

/-! # The left Apéry rectangles through scale `7/250` -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left.RectangleLow

open MovingCells

inductive Rule where
  | physical (i : ℕ)
  | nested (i : ℕ)
  | pair (arity i j : ℕ)
  | eight (i : ℕ)
  | suffix (i : ℕ)

def cap : Rule → ℚ → ℚ → ℚ
  | .physical i, s, a => max 0 (s - ((i : ℚ) + 1) * a)
  | .nested _, _, _ => 0
  | .pair h i j, s, a =>
    let loss : ℚ := if i = j then 1 else 1 / 2
    let rate : ℚ := if h = 2 then 1 / 2 else 48 / 133
    rate * a + loss * max 0 (2 * s - 1 / h - ((i : ℚ) + j + 1 / h) * a)
  | .eight _, _, a => a / 7
  | .suffix _, _, _ => 3823 / 10296000

def positive (bins : ℕ) : Rule → List ℕ
  | .physical i | .eight i => [i]
  | .nested i => [i + 1]
  | .pair _ i j => [i, j]
  | .suffix i => List.range' i (bins - i)

def negative : Rule → List ℕ
  | .nested i => [i]
  | _ => []

structure Geometry where
  s0 : NQ
  s1 : NQ
  a0 : NQ
  a1 : NQ
  bins : ℕ

def ruleOK (B : Geometry) : Rule → Bool
  | .physical i => decide (i < B.bins)
  | .nested i => decide (i + 1 < B.bins)
  | .pair h i j => decide ((h = 2 ∨ h = 3) ∧ i ≤ j ∧ j < B.bins)
  | .eight i => decide (i < B.bins ∧ 1 / 40 ≤ B.a0.val ∧ 8 * (B.s1.val - i * B.a0.val) ≤ 1 + B.a0.val)
  | .suffix i => decide (i = 10 ∧ i ≤ B.bins ∧ B.s1.val ≤ 6139 / 20240 ∧
    31353 / 1144000 ≤ B.a0.val ∧ B.a1.val ≤ 47369 / 1716000)

def goal (s : ℚ) : ℚ := (4 * s - 1 / 2) / 13

def Geometry.cell (B : Geometry) (rows : List Row) : Cell :=
  ⟨B.s0, B.s1, B.a0, B.a1, SQ.ofNQ (NQ.ofFrac 4 13),
    SQ.negate (SQ.ofNQ (NQ.ofFrac 1 26)), B.bins, rows⟩

def rowOK (B : Geometry) (r : Rule × Row) : Bool :=
  letI : DecidableEq ℚ := fun _ _ => decidable_of_iff' _ Rat.eq_iff_mul_eq_mul
  ruleOK B r.1 &&
    decide (r.2.pos = positive B.bins r.1 ∧ r.2.neg = negative r.1 ∧
      r.2.cost00.val = cap r.1 B.s0.val B.a0.val ∧ r.2.cost01.val = cap r.1 B.s0.val B.a1.val ∧
      r.2.cost10.val = cap r.1 B.s1.val B.a0.val ∧ r.2.cost11.val = cap r.1 B.s1.val B.a1.val)

def leanCost (θ : ℚ) (k : ℕ) (a : ℚ) : ℚ := ((k : ℚ) + 1) * θ * a

def trimCost (θ : ℚ) (k : ℕ) (s a : ℚ) : ℚ :=
  (k : ℚ) * θ * a + max 0 (s - 1 / 6 - (3 * (k : ℚ) - 2) * a / 6)

def peakCost (θ : ℚ) (k : ℕ) (s : ℚ) : ℚ :=
  ((k : ℚ) + 1) * θ * (6 * s - 1) / (3 * (k : ℚ) - 2 + 6 * θ)

def shiftedOK (B : Geometry) (θ : ℚ) (k : ℕ) : Bool :=
  if B.s1.val < k * B.a0.val ∨ ((k : ℚ) + 1) * B.a1.val ≤ B.s0.val then true
  else
    (decide (leanCost θ k B.a1.val ≤ goal B.s0.val) ||
      ([B.s0.val, B.s1.val].all fun s => [B.a0.val, B.a1.val].all fun a =>
        decide (trimCost θ k s a ≤ goal s))) ||
    ([B.s0.val, B.s1.val].all fun s => decide (peakCost θ k s ≤ goal s ∧ s * θ ≤ goal s))

inductive Plan where
  | shifted
  | dual (rows : List (Rule × Row))

structure Witness where
  box : Geometry
  plan : Plan

def Witness.cell (W : Witness) : Cell :=
  W.box.cell (match W.plan with | .shifted => [] | .dual rows => rows.map Prod.snd)

def Witness.ok (W : Witness) : Bool :=
  match W.plan with
  | .shifted => (List.range' 7 7).all (shiftedOK W.box (24 / 133))
  | .dual rows => rows.all (rowOK W.box) && cellOK (W.box.cell (rows.map Prod.snd))

structure Slab where
  lo : NQ
  hi : NQ
  cells : List Witness

def Slab.ok (S : Slab) : Bool :=
  S.cells.all Witness.ok &&
    scaleCover S.lo S.hi (NQ.ofFrac 7 250) (S.cells.map Witness.cell) (NQ.ofFrac 133 5720)

end Erdos361.Certificates.Row26Left.RectangleLow
