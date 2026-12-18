module

public import Erdos361.Certificates.Kernel

/-! # Kernel checker for the order-39 and order-51 receiver cells -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

/-- The two label sets, encoded as masks. -/
structure Pair where
  /-- The long label set. -/
  long : ℕ
  /-- The short label set. -/
  short : ℕ

/-- Membership in a binary mask, on natural literals. -/
def maskMem (bits r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div bits (2 ^ r)) 2) 1

/-- One lower-bound witness for a label's onset. -/
inductive Witness where
  /-- The least positive member's scale. -/
  | minimum
  /-- The short cutoff for a label outside the short support. -/
  | short
  /-- The long cutoff for a label outside the long support. -/
  | long
  /-- A complement to `h` copies of this label, expressed as a mixed word. -/
  | tail (h : ℕ) (long short : List ℕ)

/-- The common denominator of the subdivision coordinates. -/
def mesh : ℕ := 1419264000

/-- A rectangle with endpoints in units of `1 / mesh`. -/
structure Box where
  /-- Lower scale endpoint. -/
  aLo : ℕ
  /-- Upper scale endpoint. -/
  aHi : ℕ
  /-- Lower short-cutoff endpoint. -/
  tLo : ℕ
  /-- Upper short-cutoff endpoint. -/
  tHi : ℕ

/-- Initial rectangle containing the feasible `(a,t)` domain. -/
def root : Box := ⟨mesh / 50, mesh / 25, 0, 13 * mesh / 100⟩

/-- Subdivide one rectangle, or check one box with its onset witnesses. -/
inductive Tree where
  /-- A box ruled out by the feasibility constraints. -/
  | void
  /-- One onset witness per residue label. -/
  | leaf (ws : List Witness)
  /-- Subdivide at the midpoint of the scale interval. -/
  | splitA (left right : Tree)
  /-- Subdivide at the midpoint of the short-cutoff interval. -/
  | splitT (left right : Tree)

/-- Midpoint of the scale endpoints, rounded down to the lattice. -/
def Box.aMid (c : Box) : ℕ := Nat.div (Nat.add c.aLo c.aHi) 2

/-- Midpoint of the cutoff endpoints, rounded down to the lattice. -/
def Box.tMid (c : Box) : ℕ := Nat.div (Nat.add c.tLo c.tHi) 2

/-- Interpret a subdivision coordinate. -/
def coord (v : ℕ) : NQ := NQ.ofFrac v mesh

/-- Upper endpoint of the receiver cutoff range. -/
def endCut : NQ := NQ.ofFrac 5 21

/-- The cutoff at which the benchmark changes slope. -/
def knot : NQ := NQ.ofFrac 19 80

/-- The start of the receiver cutoff range. -/
def startCut : NQ := NQ.ofFrac 2 9

/-- The long cutoff at one lattice point. -/
def longAt (a t : ℕ) : NQ :=
  NQ.tsub (NQ.divNat (NQ.add (NQ.ofNat 1) (coord a)) 4) (coord t)

/-- The term subtracted from `p*u + q*t`, in units of `1/44`. -/
def slopeNum (e : ℕ) : ℕ := cond (Nat.beq e 39) 44 80

/-- The receiver margin at the two possible orders. -/
def margin (e : ℕ) : NQ :=
  cond (Nat.beq e 39) (NQ.ofFrac 2477 780000) (NQ.ofFrac 2244797 459459000)

/-- The benchmark before deducting the margin. -/
def benchmark (s : NQ) : NQ :=
  NQ.max (NQ.divNat (NQ.tsub (NQ.nsmul 3 s) (NQ.ofFrac 3 10)) 11)
    (NQ.tsub s (NQ.ofFrac 1 5))

/-- The least cutoff still feasible in a box. -/
def Box.lowerCut (c : Box) : NQ := NQ.max startCut (longAt c.aLo c.tHi)

/-- An adverse-corner upper bound for the mixed-word tail start. -/
def Box.upperTail (e : ℕ) (c : Box) (p q : ℕ) : NQ :=
  let a := cond (Nat.ble (slopeNum e) (Nat.mul 11 p)) c.aHi c.aLo
  let t := cond (Nat.ble p q) c.tHi c.tLo
  NQ.tsub (NQ.add (NQ.nsmul p (longAt a t)) (NQ.nsmul q (coord t)))
    (NQ.mul (NQ.ofFrac (slopeNum e) 44) (coord a))

/-- Sum the representatives of one word. -/
def wordSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add x (wordSum xs)

/-- Check that one witness supplies the proposed lower bound. -/
def witnessOK (e : ℕ) (ab : Pair) (r : ℕ) : Witness → Bool
  | .minimum => true
  | .short => !maskMem ab.short r
  | .long => !maskMem ab.long r
  | .tail h long short =>
    Nat.ble 1 h && Nat.ble h e &&
    Nat.ble 2 (Nat.add long.length short.length) &&
    Nat.ble (Nat.add long.length short.length) 13 &&
    long.all (fun x => Nat.blt x e && maskMem ab.long x) &&
    short.all (fun x => Nat.blt x e && maskMem ab.short x) &&
    Nat.beq (Nat.mod (Nat.add (Nat.mul h r) (Nat.add (wordSum long) (wordSum short))) e) 3

/-- The lower onset derived from one witness, with both subtractions truncated at zero. -/
def witnessHeight (e : ℕ) (c : Box) : Witness → NQ
  | .minimum => coord c.aLo
  | .short => coord c.tLo
  | .long => longAt c.aLo c.tHi
  | .tail h long short =>
    NQ.divNat (NQ.tsub (NQ.ofNat 1) (c.upperTail e long.length short.length)) h

/-- The total upper score for a fixed cutoff. -/
def score (e : ℕ) (c : Box) (ws : List Witness) (s : NQ) : NQ :=
  (List.range e).foldr (fun r rest =>
    NQ.add (NQ.tsub s (witnessHeight e c (ws[r]?.getD .minimum))) rest) (NQ.ofNat 0)

/-- Compare without truncating the subtraction of the margin. -/
def scoreOK (e : ℕ) (c : Box) (ws : List Witness) (s : NQ) : Bool :=
  NQ.le (NQ.add (score e c ws s) (NQ.nsmul e (margin e))) (NQ.nsmul e (benchmark s))

/-- A rejected box contains no feasible receiver parameters. -/
def voidOK (c : Box) : Bool :=
  Nat.blt c.tHi c.aLo || Nat.blt (Nat.add mesh c.aHi) (Nat.mul 8 c.tLo) ||
    NQ.lt endCut c.lowerCut

/-- Check a subdivision tree and the three cutoff inequalities in each feasible leaf. -/
def treeOK (e : ℕ) (ab : Pair) (c : Box) : Tree → Bool
  | .void => voidOK c
  | .leaf ws =>
    Nat.beq ws.length e && (List.range e).all (fun r => witnessOK e ab r (ws[r]?.getD .minimum)) &&
    NQ.le c.lowerCut knot && scoreOK e c ws c.lowerCut &&
    scoreOK e c ws knot && scoreOK e c ws endCut
  | .splitA left right =>
    treeOK e ab { c with aHi := c.aMid } left && treeOK e ab { c with aLo := c.aMid } right
  | .splitT left right =>
    treeOK e ab { c with tHi := c.tMid } left && treeOK e ab { c with tLo := c.tMid } right

end Erdos361.Certificates.T4Receivers
