module

public import Erdos361.Certificates.Row3Grid.Checker

/-! # Kernel checker for the lower scale cover of Row 3

The bins descend from `67/220` with width `a/k`. Each certificate splits on the
rate of a projected power. The low-rate branch bounds its whole window, and the
other branch supplies density bounds below the window's cutoff. At each leaf
the weighted rows cover every bin and the affine cost passes at both endpoints.
-/

@[expose] public section

namespace Erdos361.Certificates.Row3Lower

structure Cell where
  lo : ℚ
  hi : ℚ
  mesh : ℕ
  size : ℕ

structure Power where
  index : ℕ
  period : ℕ
  arity : ℕ
  deriving DecidableEq

inductive Row where
  | width (i : ℕ)
  | short (i : ℕ)
  | translate (i : ℕ)
  | pair (q p i j : ℕ)
  | pure (power : Power)
  | physical (power : Power)
  | infinite (power : Power)
  | finite (power : Power) (j : ℕ)
  | finiteShort (power : Power) (j : ℕ)

inductive Tree where
  | leaf (den : ℕ) (rows : List (Row × ℕ))
  | split (power : Power) (low high : Tree)

def cut : ℚ := 67 / 220

def goal : ℚ := 3 / 55

def offset (L : Cell) (i : ℕ) : ℚ := (i : ℚ) / L.mesh

def top (L : Cell) (a : ℚ) (i : ℕ) : ℚ := cut - offset L i * a

def remaining (L : Cell) (a : ℚ) (i : ℕ) : ℚ := top L a i - a

def density (h : ℕ) : ℚ := (Row3Grid.pureCap h).val

def cellOK (L : Cell) : Bool :=
  decide ((11 / 500 : ℚ) ≤ L.lo) && decide (L.lo ≤ L.hi) &&
    decide (L.hi ≤ (1 / 25 : ℚ)) && Nat.blt 0 L.mesh && Nat.blt 0 L.size &&
    decide (top L L.lo L.size ≤ L.lo) &&
    decide (0 ≤ top L L.hi (L.size - 1))

def powerOK (L : Cell) (w : Power) : Bool :=
  Nat.blt w.index L.size && Nat.blt 0 w.period && Nat.ble 3 w.arity &&
    decide ((w.arity : ℚ) * top L L.lo w.index ≤ 1 + (w.period : ℚ) * L.lo)

def hasPower (choices : List (Power × Bool)) (w : Power) (high : Bool) : Bool :=
  decide ((w, high) ∈ choices)

def rowOK (L : Cell) (choices : List (Power × Bool)) : Row → Bool
  | .width i | .short i => Nat.blt i L.size
  | .translate i => Nat.ble L.mesh i && Nat.blt i L.size
  | .pair q p i j =>
    Nat.blt i L.size && Nat.blt j L.size &&
      decide ((q = 2 ∧ (p = 1 ∨ p = 2)) ∨ (q = 3 ∧ p = 1)) &&
      decide ((q : ℚ) * (top L L.lo i + top L L.lo j) ≤ 1 + (p : ℚ) * L.lo)
  | .pure w | .physical w => powerOK L w
  | .infinite w => powerOK L w && hasPower choices w false
  | .finite w j | .finiteShort w j =>
    powerOK L w && hasPower choices w true && Nat.ble w.index j && Nat.blt j L.size

def pointCoeff (i x : ℕ) : ℤ := if i = x then 1 else 0

def windowCoeff (L : Cell) (i p x : ℕ) : ℤ :=
  if i ≤ x ∧ x < i + p * L.mesh then 1 else 0

def coeff (L : Cell) (x : ℕ) : Row → ℤ
  | .width i | .short i | .finite _ i | .finiteShort _ i => pointCoeff i x
  | .translate i => pointCoeff i x - pointCoeff (i - L.mesh) x
  | .pair _ p i j => windowCoeff L i p x + windowCoeff L j p x
  | .pure w | .physical w | .infinite w => windowCoeff L w.index w.period x

def constant (L : Cell) : Row → ℚ
  | .short i => if 0 ≤ remaining L L.hi i then cut else max 0 (remaining L L.lo i)
  | .physical w =>
    max ((w.period : ℚ) * L.hi / w.arity) (density w.arity * max 0 (remaining L L.lo w.index))
  | .finiteShort w j => density w.arity * max 0 (remaining L L.lo j)
  | _ => 0

def slope (L : Cell) : Row → ℚ
  | .width _ => 1 / L.mesh
  | .short i => if 0 ≤ remaining L L.hi i then -(offset L i + 1) else 0
  | .pair q p _ _ => if q = 2 then (p : ℚ) / 2 else 24 / 67
  | .pure w => (w.period : ℚ) * density w.arity
  | .infinite w => (w.period : ℚ) / w.arity
  | .finite w _ => density w.arity / L.mesh
  | _ => 0

def bound (L : Cell) (r : Row) (a : ℚ) : ℚ := constant L r + slope L r * a

def load (L : Cell) (rows : List (Row × ℕ)) (x : ℕ) : ℤ :=
  (rows.map fun r => Int.mul r.2 (coeff L x r.1)).sum

def cost (L : Cell) (rows : List (Row × ℕ)) (a : ℚ) : ℚ :=
  (rows.map fun r => r.2 * bound L r.1 a).sum

def leafOK (L : Cell) (choices : List (Power × Bool)) (den : ℕ) (rows : List (Row × ℕ)) : Bool :=
  Nat.blt 0 den && (rows.all fun r => rowOK L choices r.1) &&
    ((List.range L.size).all fun x => decide ((den : ℤ) ≤ load L rows x)) &&
    decide (cost L rows L.lo ≤ den * goal) && decide (cost L rows L.hi ≤ den * goal)

def treeOK (L : Cell) (choices : List (Power × Bool)) : Tree → Bool
  | .leaf den rows => leafOK L choices den rows
  | .split w low high => powerOK L w &&
    treeOK L ((w, false) :: choices) low && treeOK L ((w, true) :: choices) high

def chainOK (high : ℚ) : ℚ → List Cell → Bool
  | prev, [] => decide (high ≤ prev)
  | prev, L :: rest =>
    decide (L.lo ≤ prev) && decide (prev ≤ L.hi) && chainOK high L.hi rest

end Erdos361.Certificates.Row3Lower
