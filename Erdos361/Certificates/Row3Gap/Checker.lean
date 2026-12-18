module

public import Erdos361.Certificates.Row3Lower.Checker

/-! # Kernel checker for the middle gap of Row 3

The bins ascend in units of the least member. A leaf combines signed rows
using positive rational weights and pays for every uncovered bin at its full
site width. A split uses both alternatives of the same projected power.
-/

@[expose] public section

namespace Erdos361.Certificates.Row3Gap

open Row3Lower (Power cut goal)

structure Cell where
  lo : ℚ
  hi : ℚ
  mesh : ℕ
  size : ℕ

structure Row where
  terms : List (ℕ × ℤ)
  cap : ℚ
  weight : ℚ

inductive Tree where
  | leaf (rows : List Row)
  | split (power : Power) (fixed growing : Tree)

def nlo (L : Cell) : ℚ := 1 / L.hi

def edge (L : Cell) (i : ℕ) : ℚ := cut / L.lo - ((L.size : ℚ) - i) / L.mesh

def siteCap (L : Cell) (i : ℕ) : ℚ := edge L (i + 1) - max 1 (edge L i)

def cellOK (L : Cell) : Bool :=
  decide ((2921 / 70400 : ℚ) ≤ L.lo) && decide (L.lo ≤ L.hi) &&
    decide (L.hi ≤ (4283 / 100000 : ℚ)) && Nat.blt 0 L.mesh && Nat.blt 0 L.size &&
    decide (edge L 0 ≤ 1) && decide (1 < edge L 1)

def powerOK (L : Cell) (w : Power) : Bool :=
  Nat.blt w.index L.size && Nat.blt 0 w.period && Nat.ble w.period 4 && Nat.ble 2 w.arity &&
    decide ((w.arity : ℚ) * edge L (w.index + 1) ≤ nlo L + w.period)

def rowOK (L : Cell) (r : Row) : Bool :=
  decide (0 < r.weight) && r.terms.all (fun t => Nat.blt t.1 L.size)

def coeff (r : Row) (x : ℕ) : ℤ :=
  (r.terms.map fun t => if t.1 = x then t.2 else 0).sum

def load (rows : List Row) (x : ℕ) : ℚ :=
  (rows.map fun r => r.weight * coeff r x).sum

def residual (rows : List Row) (x : ℕ) : ℚ := max 0 (1 - load rows x)

def score (L : Cell) (rows : List Row) : ℚ :=
  (rows.map fun r => r.weight * r.cap).sum +
    ((List.range L.size).map fun x => residual rows x * siteCap L x).sum

def leafOK (L : Cell) (rows : List Row) : Bool :=
  rows.all (rowOK L) && decide (score L rows ≤ goal * nlo L)

def treeOK (L : Cell) : Tree → Bool
  | .leaf rows => leafOK L rows
  | .split w fixed growing => powerOK L w && treeOK L fixed && treeOK L growing

def chainOK (high : ℚ) : ℚ → List Cell → Bool
  | prev, [] => decide (high ≤ prev)
  | prev, L :: rest =>
    decide (L.lo ≤ prev) && decide (prev ≤ L.hi) && chainOK high L.hi rest

end Erdos361.Certificates.Row3Gap
