module

public import Erdos361.Certificates.Row15Cells.Statements
public import Erdos361.Certificates.Row15Cells.Affine

/-! # The exact checker for the Row 15 scale cover -/

@[expose] public section

namespace Erdos361.Certificates.Row15Cells

/-- Each passing donor type stores the arity and, for a direct hit, its shift. -/
inductive TypeGate where
  | straddle (h j : ℕ)
  | wideLower (h : ℕ)
  | wideSpan (h : ℕ)

/-- The gate for a particular difference step and Lev parameter. -/
structure TypeRow where
  /-- Difference step. -/
  d : ℕ
  /-- Lev parameter. -/
  k : ℕ
  /-- Selected witness. -/
  gate : TypeGate

/-- The short word or donor test assigned to a closed scale cell. -/
inductive Witness where
  | one (arity : ℕ)
  | donor (powers : List ℕ) (limit : ℕ) (rows : List TypeRow)

/-- A closed scale interval and its certificate data. -/
structure Cell where
  /-- Left endpoint. -/
  lo : NQ
  /-- Right endpoint. -/
  hi : NQ
  /-- The route valid on the whole interval. -/
  witness : Witness

/-- The ramp value at the lower cutoff of a slab. -/
def rampQ (s : NQ) : NQ := ((s.nsmul 2).tsub ⟨1, 5⟩).divNat 7

/-- The left endpoint of the scale cover. -/
def scaleLoQ (i : Fin 4) : NQ := (lowerQ i).tsub ⟨1, 5⟩

/-- The right endpoint of the scale cover. -/
def scaleHiQ (i : Fin 4) : NQ := (NQ.ofFrac 1 5).tsub (rampQ (lowerQ i))

/-- The encoded sum of window rates. -/
def totalRateQ : List ℕ → NQ
  | [] => ⟨0, 0⟩
  | h :: hs => (Row15Rates.rho h).add (totalRateQ hs)

/-- The normalized left Lev endpoint as an affine expression. -/
def leftA (b m : Affine) (d k h : ℕ) : Affine :=
  ((Affine.arg.nsmul (Nat.sub h (Nat.mul 2 k))).add (b.nsmul (Nat.mul 2 k))).sub
    (m.nsmul (Nat.mul (Nat.mul k (Nat.succ k)) d))

/-- The normalized right Lev endpoint as an affine expression. -/
def rightA (m : Affine) (d k h : ℕ) : Affine :=
  (Affine.arg.nsmul h).add (m.nsmul (Nat.mul (Nat.mul k (Nat.succ (Nat.sub h k))) d))

/-- The width computed from the lower span ratio. -/
def lowerWidthA (m : Affine) (d k h : ℕ) : Affine :=
  m.nsmul (Nat.mul (Nat.mul k (Nat.add (Nat.sub h (Nat.mul 2 k)) 2)) d)

/-- The width computed from the physical span. -/
def spanWidthA (b m : Affine) (d k h : ℕ) : Affine :=
  (m.nsmul (Nat.mul (Nat.mul (Nat.mul 2 k) (Nat.succ k)) d)).sub
    ((b.sub Affine.arg).nsmul (Nat.sub (Nat.mul 4 k) h))

/-- Check the chosen endpoint inequalities for one Lev type. -/
def typeCheck (lo hi : NQ) (b m : Affine) (d k : ℕ) (gate : TypeGate) : Bool :=
  let one := Affine.constant (NQ.ofNat 1)
  let a := Affine.arg
  let left := leftA b m d k
  Nat.beq (Nat.mod 60 d) 0 && match gate with
  | .straddle h j =>
      Nat.ble (Nat.mul 2 k) h && Nat.beq (Nat.mod (Nat.add h j) d) 0 &&
        (one.sub ((left h).add (a.nsmul j))).checkLT lo hi &&
        (((rightA m d k h).add (a.nsmul j)).sub one).checkLT lo hi
  | .wideLower h =>
      Nat.ble (Nat.mul 2 k) h && Nat.beq (Nat.mod h d) 0 && Nat.ble (Nat.mul 4 k) h &&
        (one.sub (left h)).checkLT lo hi &&
        ((lowerWidthA m d k h).sub (a.nsmul d)).checkLT lo hi
  | .wideSpan h =>
      Nat.ble (Nat.mul 2 k) h && Nat.beq (Nat.mod h d) 0 && Nat.blt h (Nat.mul 4 k) &&
        (one.sub (left h)).checkLT lo hi &&
        ((spanWidthA b m d k h).sub (a.nsmul d)).checkLT lo hi

/-- Check that each positive type within the product bound has a passing witness. -/
def typesCheck (lo hi : NQ) (b m : Affine) (limit : ℕ) (rows : List TypeRow) : Bool :=
  (List.range (Nat.succ limit)).all fun d =>
    (List.range (Nat.succ limit)).all fun k =>
      !(Nat.blt 0 d && Nat.blt 0 k && Nat.ble (Nat.mul d k) limit) ||
      rows.any fun row => Nat.beq row.d d && Nat.beq row.k k && typeCheck lo hi b m d k row.gate

/-- The cutoff after removing a specified number of windows. -/
def cutoffA (U : NQ) (j : ℕ) : Affine :=
  (Affine.constant U).sub (Affine.arg.nsmul j)

/-- The positive mass that would have to remain under strict excess. -/
def massA (M : NQ) (powers : List ℕ) : Affine :=
  (Affine.constant M).sub (Affine.arg.mul (totalRateQ powers))

/-- Check one deleted window at its original position. -/
def windowCheck (lo hi U : NQ) (h i : ℕ) : Bool :=
  let t := cutoffA U i
  let budget := (Affine.constant (NQ.ofNat 1)).add Affine.arg
  Nat.ble 4 h && Nat.ble h 20 && t.checkLE lo hi && (budget.sub (t.nsmul h)).checkLE lo hi

/-- Check a cell and its selected one-window or retained-donor route. -/
def checkCell (U M : NQ) (c : Cell) : Bool :=
  let a := Affine.arg
  let budget := (Affine.constant (NQ.ofNat 1)).add a
  let upper := Affine.constant U
  let target := Affine.constant M
  match c.witness with
  | .one h =>
      let spare := target.sub (a.mul (Row15Rates.rho h))
      Nat.ble 4 h && Nat.ble h 20 &&
        (a.sub (upper.divNat 2)).checkLE c.lo c.hi &&
        spare.checkLE c.lo c.hi &&
        (spare.sub (upper.sub (budget.divNat h))).checkLE c.lo c.hi
  | .donor powers limit rows =>
      let b := cutoffA U powers.length
      let m := massA M powers
      Nat.ble powers.length 2 &&
        (powers.zipIdx).all (fun (h, i) => windowCheck c.lo c.hi U h i) &&
        (b.sub a).checkLE c.lo c.hi &&
        m.checkLT c.lo c.hi &&
        ((m.nsmul (Nat.succ limit)).sub (b.sub a)).checkLT c.lo c.hi &&
        typesCheck c.lo c.hi b m limit rows

/-- Check that the cells meet consecutively and reach the upper endpoint. -/
def chainCheck (U M stop current : NQ) : List Cell → Bool
  | [] => false
  | c :: cs =>
      NQ.le c.lo current && NQ.le current c.hi && checkCell U M c &&
        (match cs with
        | [] => NQ.le stop c.hi
        | _ :: _ => chainCheck U M stop c.hi cs)

/-- Check the scale cover of one cutoff slab. -/
def slabCheck (i : Fin 4) (cells : List Cell) : Bool :=
  chainCheck (upperQ i) (rampQ (lowerQ i)) (scaleHiQ i) (scaleLoQ i) cells

end Erdos361.Certificates.Row15Cells
