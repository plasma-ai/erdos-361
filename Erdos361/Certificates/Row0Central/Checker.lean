module

public import Erdos361.Certificates.Kernel

/-! # Rational scale intervals for the central Hall comparison -/

@[expose] public section

namespace Erdos361.Certificates.Row0Central

/-- One arithmetic cell with its number of windows and selected mixed word. -/
structure Cell where
  /-- Lower endpoint. -/
  lo : NQ
  /-- Upper endpoint. -/
  hi : NQ
  /-- Number of minimum-length windows, including the top one. -/
  windows : ℕ
  /-- The shorter slot of the mixed word. -/
  slot : ℕ
  /-- Multiplicity of the shorter slot. -/
  arity : ℕ

/-- One original Hall interval, with its reduced-ray arithmetic refinement. -/
structure Block where
  /-- Lower endpoint. -/
  lo : NQ
  /-- Upper endpoint. -/
  hi : NQ
  /-- The arithmetic cells used within the interval. -/
  cells : List Cell

/-- The cutoff as a kernel rational. -/
def cutoff : NQ := NQ.ofFrac 7 30

/-- Natural arithmetic checks for window counts and the mixed-word budget. -/
def cellOK (c : Cell) : Bool :=
  (NQ.ofNat 0).lt c.lo &&
  (c.lo.nsmul c.windows).lt cutoff &&
  cutoff.le (c.lo.nsmul (c.windows + 1)) &&
  (c.hi.nsmul c.windows).le cutoff &&
  Nat.blt 0 c.slot && Nat.blt c.slot c.windows &&
  Nat.blt 0 c.arity && Nat.ble c.arity 4 &&
  (cutoff.nsmul (4 + c.arity)).le
    (((NQ.ofNat 1).add c.lo).add (c.lo.nsmul (c.arity * c.slot)))

/-- An ordered list tiles a rational interval and passes every item check. -/
def chainOK {α : Type} (lo hi : α → NQ) (ok : α → Bool) (finish : NQ) :
    NQ → List α → Bool
  | start, [] => start.le finish && finish.le start
  | start, c :: rest =>
    start.le (lo c) && (lo c).le start && (lo c).lt (hi c) && ok c &&
      chainOK lo hi ok finish (hi c) rest

/-- The inner cells tile the original interval. -/
def blockOK (b : Block) : Bool :=
  chainOK Cell.lo Cell.hi cellOK b.hi b.lo b.cells

/-- The original cells tile the full central scale range. -/
def coverOK (bs : List Block) : Bool :=
  chainOK Block.lo Block.hi blockOK (NQ.ofFrac 2 45) (NQ.ofFrac 11 1000) bs

end Erdos361.Certificates.Row0Central
