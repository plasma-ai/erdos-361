module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.GCD.Basic

/-! # Kernel search of the bounded missing-thirteen quotients

The certificate gives an action for each prefix in a level. The checker constructs each
successor level from the current one and verifies every terminal bound or subtree exclusion.
-/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- A matching listed as pairs of residue labels. -/
abbrev Edges := List (ℕ × ℕ)

/-- How an eligible support equal to an inspected prefix is handled. -/
inductive Terminal where
  | site
  | period (step : ℕ)
  | matching (edges : Edges)
  | width (unit representative : ℕ)

/-- A census action either bounds the entire subtree or checks the prefix and continues. -/
inductive Action where
  | site
  | prefix (edges : Edges)
  | pool (edges : Edges)
  | cosets
  | grow (terminal : Terminal)

namespace CensusKernel

/-- The occupied residues and the second through fourth sumsets, stored as binary masks. -/
structure Sums where
  /-- The support. -/
  one : ℕ
  /-- The two-fold sumset. -/
  two : ℕ
  /-- The three-fold sumset. -/
  three : ℕ
  /-- The four-fold sumset. -/
  four : ℕ

/-- An increasing prefix and the remaining labels it can use. -/
structure Node where
  /-- The sumsets of the prefix. -/
  sums : Sums
  /-- The mask of candidate labels, all greater than the labels of the prefix. -/
  remaining : ℕ

/-- The normalized orders and targets compatible with divisibility by `60060`. -/
def pairs : List (ℕ × ℕ) := (List.range' 2 62).flatMap fun e =>
  (List.range' 1 (Nat.sub e 1)).filterMap fun b =>
    cond (Nat.beq (Nat.mod e b) 0 && Nat.beq (Nat.mod b (Nat.gcd e 60060)) 0)
      (some (e, b)) none

/-- The mask of a single residue. -/
def bit (x : ℕ) : ℕ := Nat.shiftLeft 1 x

/-- The increasing list of labels encoded by a mask. -/
def labels (e mask : ℕ) : List ℕ := (List.range e).filter mask.testBit

/-- The mask of a list of labels. -/
def maskOf : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.lor (bit x) (maskOf xs)

/-- The number of occupied residues below the order. -/
def rank : ℕ → ℕ → ℕ
  | 0, _ => 0
  | e + 1, mask => Nat.add (Nat.mod mask 2) (rank e (Nat.div mask 2))

/-- Translate a mask by the reduced label `x`. -/
def rotate (e mask x : ℕ) : ℕ :=
  Nat.mod (Nat.lor (Nat.shiftLeft mask x) (Nat.shiftRight mask (Nat.sub e x))) (bit e)

/-- Add a label and update the four sumsets using all possible copies of that label. -/
def extend (e : ℕ) (sums : Sums) (x : ℕ) : Sums :=
  let p := Nat.lor sums.one (bit x)
  let q := Nat.lor sums.two (rotate e p x)
  let t := Nat.lor sums.three (rotate e q x)
  ⟨p, q, t, Nat.lor sums.four (rotate e t x)⟩

/-- Reflected double-sum cardinal bound. -/
def doubleCap (e : ℕ) : ℕ := Nat.div (Nat.sub e (Nat.sub 2 (Nat.mod e 2))) 2

/-- The rank limit from the double-sum cardinal bound and aperiodic Kneser. -/
def rankCap (e : ℕ) : ℕ := Nat.div (Nat.succ (doubleCap e)) 2

/-- A site bound for all supports of at most the given rank. -/
def siteOK (e r : ℕ) : Bool := Nat.ble (Nat.mul 3440 r) (Nat.mul 500 e)

/-- A sufficient rectangle cap for every support of at most the given rank. -/
def rectCap (e r : ℕ) : ℕ := Nat.div (Nat.sub (Nat.mul 500 e) (Nat.mul 60 r)) 1690

/-- A candidate label survives if it does not already violate the double or fourfold test. -/
def children (e b : ℕ) (node : Node) : List (ℕ × Sums) :=
  if Nat.ble (rankCap e) (rank e node.sums.one) then [] else
    (labels e node.remaining).filterMap fun x =>
      let next := extend e node.sums x
      cond (Nat.ble (rank e next.two) (doubleCap e) && !next.four.testBit b)
        (some (x, next)) none

/-- The node opened for each next label in increasing order, unless the site bound covers
its whole subtree. -/
def descendants (e : ℕ) : List (ℕ × Sums) → List Node
  | [] => []
  | (_, sums) :: next =>
    let rest := maskOf (next.map Prod.fst)
    if siteOK e (Nat.add (rank e sums.one) (rank e rest)) then [] else
      ⟨sums, rest⟩ :: descendants e next

/-- Scan matching edges with the masks of used left and right vertices. -/
def matchingScan (e vertices possible : ℕ) : Edges → ℕ → ℕ → Bool
  | [], _, _ => true
  | (x, y) :: rest, left, right =>
    Nat.blt x e && Nat.blt y e && vertices.testBit x && vertices.testBit y &&
      !left.testBit x && !right.testBit y && !possible.testBit (Nat.mod (Nat.add x y) e) &&
      matchingScan e vertices possible rest (Nat.lor left (bit x)) (Nat.lor right (bit y))

/-- Check that the pairs use different endpoints in each part and have sums outside the
possible support. -/
def matchingOK (e vertices possible : ℕ) (edges : Edges) : Bool :=
  matchingScan e vertices possible edges 0 0

/-- A full coset in the pool that can be added to the prefix without hitting the target. -/
def eligibleCoset (e b : ℕ) (sums : Sums) (pool maximum d r : ℕ) : Bool :=
  let xs := (List.range e).filter fun x => Nat.beq (Nat.mod x d) r
  let full := maskOf xs
  xs.all pool.testBit && Nat.ble (rank e (Nat.lor sums.one full)) maximum &&
    !(xs.foldl (extend e) sums).four.testBit b

/-- Exclude every stabilizer order capable of making a rectangle exceed the cap. -/
def cosetsOK (e b : ℕ) (sums : Sums) (pool maximum bound : ℕ) : Bool :=
  Nat.ble (Nat.succ maximum) bound && (List.range' 2 (Nat.sub maximum 1)).all fun h =>
    let d := Nat.div e h
    let needed := max 1 (Nat.div bound h)
    !(Nat.beq (Nat.mod e h) 0) || Nat.blt maximum (Nat.mul h needed) ||
      Nat.blt ((List.range d).filter (eligibleCoset e b sums pool maximum d)).length needed

/-- Check the bound for the support equal to the prefix. -/
def terminalOK (e b : ℕ) (widths : List ℕ) (sums : Sums) (terminal : Terminal) : Bool :=
  let r := rank e sums.one
  match terminal with
  | .site => siteOK e r
  | .period step => Nat.blt 0 step && Nat.blt step e && Nat.beq (rotate e sums.four step) sums.four
  | .matching edges => matchingOK e sums.one sums.one edges &&
    Nat.ble (Nat.mul 2 r) (Nat.add (rectCap e r) edges.length)
  | .width unit representative =>
    Nat.beq (Nat.gcd unit e) 1 && Nat.beq (Nat.mod (Nat.mul unit b) e) b &&
      Nat.beq (maskOf ((labels e sums.one).map fun x => Nat.mod (Nat.mul unit x) e))
        representative && widths.contains representative

/-- Execute a checked action, returning its successor nodes. -/
def advance (e b : ℕ) (widths : List ℕ) (node : Node) (action : Action) : Option (List Node) :=
  let sums := node.sums
  let kids := children e b node
  let allowed := maskOf (kids.map Prod.fst)
  let pool := Nat.lor sums.one allowed
  let size := rank e pool
  let maximum := min (rankCap e) size
  let bound := rectCap e maximum
  match action with
  | .site => cond (siteOK e maximum) (some []) none
  | .prefix edges => cond (matchingOK e sums.one pool edges &&
      Nat.ble (Nat.mul 2 maximum) (Nat.add bound edges.length)) (some []) none
  | .pool edges => cond (matchingOK e pool pool edges &&
      Nat.ble (Nat.mul 2 size) (Nat.add bound edges.length)) (some []) none
  | .cosets => cond (cosetsOK e b sums pool maximum bound) (some []) none
  | .grow terminal => cond (terminalOK e b widths sums terminal)
      (some (descendants e kids)) none

/-- Verify a level and assemble the next one. -/
def advanceLevel (e b : ℕ) (widths : List ℕ) : List Node → List Action → Option (List Node)
  | [], [] => some []
  | node :: frontier, action :: level => do
    let children ← advance e b widths node action
    let rest ← advanceLevel e b widths frontier level
    pure (children ++ rest)
  | _, _ => none

/-- Verify all levels starting at the specified frontier. -/
def checkLevels (e b : ℕ) (widths : List ℕ) : List (List Action) → List Node → Bool
  | [], frontier => frontier.isEmpty
  | level :: levels, frontier =>
    match advanceLevel e b widths frontier level with
    | none => false
    | some following => checkLevels e b widths levels following

/-- Verify the census started at `{0}` with every other label unprocessed. -/
def check (e b : ℕ) (widths : List ℕ) (levels : List (List Action)) : Bool :=
  checkLevels e b widths levels [⟨⟨1, 1, 1, 1⟩, Nat.xor (Nat.sub (bit e) 1) 1⟩]

end CensusKernel

end Erdos361.Certificates.Row0Missing13
