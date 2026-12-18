module

public import Erdos361.Certificates.Row0Missing13.CensusChecker

/-! # Kernel search of the bounded row-25 missing-thirteen quotients

The certificate gives an action for each prefix in a level. The checker constructs each
successor level from the current one and verifies every terminal bound or subtree exclusion.
The masks, sumsets, children, matchings and coset tests are those of the row-zero search; the
class, the site test and the rectangle cap are those of row 25.
-/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

open Row0Missing13 (Edges)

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

open Row0Missing13.CensusKernel (Sums Node bit labels maskOf rank rotate rankCap children
  matchingOK cosetsOK)

/-- The normalized orders and targets compatible with divisibility by `4620`. -/
def pairs : List (ℕ × ℕ) := (List.range' 2 62).flatMap fun e =>
  (List.range' 1 (Nat.sub e 1)).filterMap fun b =>
    cond (Nat.beq (Nat.mod e b) 0 && Nat.beq (Nat.mod b (Nat.gcd e 4620)) 0)
      (some (e, b)) none

/-- A site bound for all supports of at most the given rank, tested at both ends of the row. -/
def siteOK (e r : ℕ) : Bool :=
  Nat.ble (Nat.mul 73 r) (Nat.mul 12 e) && Nat.ble (Nat.mul 42 r) (Nat.mul 7 e)

/-- A sufficient rectangle cap for every support of at most the given rank, the lesser of the
caps at the two ends of the row. -/
def rectCap (e r : ℕ) : ℕ :=
  min (Nat.div (Nat.sub (Nat.mul 12 e) (Nat.mul 9 r)) 32)
    (Nat.div (Nat.sub (Nat.mul 14 e) (Nat.mul 10 r)) 37)

/-- The node opened for each next label in increasing order, unless the site bound covers
its whole subtree. -/
def descendants (e : ℕ) : List (ℕ × Sums) → List Node
  | [] => []
  | (_, sums) :: next =>
    let rest := maskOf (next.map Prod.fst)
    if siteOK e (Nat.add (rank e sums.one) (rank e rest)) then [] else
      ⟨sums, rest⟩ :: descendants e next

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

end Erdos361.Certificates.Row25Missing13
