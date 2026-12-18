module

public import Erdos361.Certificates.T7Cases.Checker
public import Erdos361.Certificates.T7Donors.Checker

/-! # Checker for the cover of anchor A2

The pieces of the A2 cover on `[1/24, 1/10]` at the cutoff `23/60`. A group piece is a checked
group whose density cases cover (`T7Cases.casesOK`). A cell piece is a checked group with a cell
without density rows (`noCase`). The donor rows `dcap` of a piece hold by a checked donor domain
in `T7Donors` that contains the scales of the group and has the cap of every cell with a donor
row as its cap and the start of the row as its cutoff (`domainOK`), or the piece has none
(`noDcap`). The intervals cover `[lo, hi]` when repeated passes over them, each extending the
covered end by every interval that starts at most at it, reach `hi` (`coverOK`). -/

@[expose] public section

namespace Erdos361.Certificates.T7Cover

open Cert8A (Aff)
open T7Phase T7Donors

/-- No cell has a donor row. -/
def noDcap (cells : List Cell) : Bool :=
  cells.all fun c => c.rows.all fun r => match r.1 with
    | .dcap _ => false
    | _ => true

/-- Every donor row starts at the edge `cut`, in a cell whose cap is `cap`. -/
def donorOK (cut cap : Aff) (g : Group) (cells : List Cell) : Bool :=
  cells.all fun c => c.rows.all fun r => match r.1 with
    | .dcap i => affEq (g.edge i) cut && (match c.donor with
      | some π => affEq π cap
      | none => false)
    | _ => true

/-- The domain `D` serves the donor rows: it contains the scales of the group, and every donor
row starts at its cutoff in a cell with its cap. -/
def domainOK (D : Domain) (g : Group) (cells : List Cell) : Bool :=
  NQ.le D.lo g.lo && NQ.le g.hi D.hi && donorOK D.c D.pi g cells

/-- The donor rows have the checked domain, or there are none. -/
def donorsOK : Option {D : Domain // D.ok = true} → Group → List Cell → Bool
  | none, _, cells => noDcap cells
  | some D, g, cells => domainOK D.1 g cells

/-- The cell has no density rows. -/
def noCase (c : Cell) : Bool :=
  c.rows.all fun r => match r.1 with
    | .half .. | .dword .. => false
    | _ => true

/-- A checked group whose density cases cover, with the domain of its donor rows. -/
structure GroupPiece where
  /-- The group. -/
  g : Group
  /-- Its cells. -/
  cells : List Cell
  /-- The strata of its cases. -/
  strata : List T7Cases.Stratum
  /-- The domain of its donor rows. -/
  donor : Option {D : Domain // D.ok = true}
  /-- The group passes. -/
  group_ok : g.ok = true
  /-- The cells pass. -/
  cells_ok : cells.all (Cell.ok g) = true
  /-- The cases cover. -/
  cases_ok : T7Cases.casesOK g cells strata = true
  /-- The domain serves the donor rows. -/
  donor_ok : donorsOK donor g cells = true

/-- A checked group with a cell without density rows, with the domain of its donor rows. -/
structure CellPiece where
  /-- The group. -/
  g : Group
  /-- Its cells. -/
  cells : List Cell
  /-- The domain of its donor rows. -/
  donor : Option {D : Domain // D.ok = true}
  /-- The group passes. -/
  group_ok : g.ok = true
  /-- The cells pass. -/
  cells_ok : cells.all (Cell.ok g) = true
  /-- A cell has no density rows. -/
  case_ok : cells.any noCase = true
  /-- The domain serves the donor rows. -/
  donor_ok : donorsOK donor g cells = true

/-- A pass over the intervals: from nothing covered, an interval that starts at most at `lo`
covers up to its end; otherwise an interval that starts at most at the covered end extends it.
Each step decides on the covered end before it goes on, so the kernel never holds a long chain of
unevaluated steps. -/
def pass (lo : NQ) : Option NQ → List (NQ × NQ) → Option NQ
  | c, [] => c
  | none, p :: ps => if NQ.le p.1 lo then pass lo (some p.2) ps else pass lo none ps
  | some c, p :: ps =>
    if NQ.le p.1 c && !NQ.le p.2 c then pass lo (some p.2) ps else pass lo (some c) ps

/-- The covered end after `n` passes over the intervals. -/
def reach (lo : NQ) (L : List (NQ × NQ)) : ℕ → Option NQ → Option NQ
  | 0, c => c
  | n + 1, c => match pass lo c L with
    | none => none
    | some x => reach lo L n (some x)

/-- The intervals cover `[lo, hi]`: as many passes as there are intervals reach `hi`. -/
def coverOK (lo hi : NQ) (L : List (NQ × NQ)) : Bool :=
  match reach lo L L.length none with
  | some c => NQ.le hi c
  | none => false

end Erdos361.Certificates.T7Cover
