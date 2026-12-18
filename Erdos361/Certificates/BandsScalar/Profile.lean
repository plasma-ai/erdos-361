module

public import Erdos361.Certificates.BandsScalar.Cover

/-! # Rational breakpoint profiles of the scalar quotient ranks -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- A new pair of small and large caps starts at the indicated integer arity. -/
abbrev Change := ℕ × Cap

/-- The scalar caps are constant from one breakpoint up to the next. -/
structure Profile where
  /-- The reciprocal band and the first relevant arity. -/
  index : ℕ
  /-- The two caps at the first relevant arity. -/
  initial : Cap
  /-- The subsequent changes in increasing order of arity. -/
  changes : List Change

/-- Evaluate a profile with given initial caps and later breakpoints. -/
def lookup (v : Cap) : List Change → ℕ → Cap
  | [], _ => v
  | (j, u) :: rest, h => if Nat.blt h j then v else lookup u rest h

/-- Both caps are extended by one below the reciprocal band. -/
def Profile.atArity (p : Profile) (h : ℕ) : Cap :=
  if Nat.blt h p.index then (NQ.ofNat 1, NQ.ofNat 1) else lookup p.initial p.changes h

/-- The real small-quotient bound at an arity. -/
noncomputable def profileSmall (p : Profile) (h : ℕ) : ℝ := real (p.atArity h).1

/-- The real large-quotient bound at an arity. -/
noncomputable def profileLarge (p : Profile) (h : ℕ) : ℝ := real (p.atArity h).2

/-- A rational reciprocal, also at zero. -/
def reciprocal (j : ℕ) : NQ := (NQ.ofNat 1).divNat j

/-- Check increasing breakpoints, decreasing caps, and the reciprocal bound. -/
def changesOK (j : ℕ) (v : Cap) : List Change → Bool
  | [] => true
  | (i, u) :: rest => Nat.blt j i && u.1.le v.1 && u.2.le v.2 &&
    (reciprocal i).le u.2 && changesOK i u rest

/-- Check the starting caps and all subsequent changes of a profile. -/
def profileOK (p : Profile) : Bool :=
  Nat.blt 0 p.index && p.initial.1.le (NQ.ofNat 1) && p.initial.2.le (NQ.ofNat 1) &&
    (reciprocal p.index).le p.initial.2 && changesOK p.index p.initial p.changes

/-- The clipped maximum of the two row caps. -/
def clipped (cap : NQ) (v : Cap) : NQ := ((v.1.divNat 2).max v.2).min cap

/-- The bottom density of a staircase. -/
def bottomValue (cap : NQ) (v : Cap) : List Change → NQ
  | [] => clipped cap v
  | (_, u) :: rest => bottomValue cap u rest

/-- The heights and sizes of the positive jumps in the sampled density. -/
def jumps (cap : NQ) (v : Cap) : List Change → List (NQ × NQ)
  | [] => []
  | (i, u) :: rest =>
    let delta := (clipped cap v).tsub (clipped cap u)
    if Nat.beq delta.num 0 then jumps cap u rest
    else (reciprocal i, delta) :: jumps cap u rest

/-- Sum literal nonnegative rationals. -/
def sumQ : List NQ → NQ
  | [] => NQ.ofNat 0
  | x :: xs => x.add (sumQ xs)

/-- Rational equality by two cross multiplications. -/
def same (x y : NQ) : Bool := x.le y && y.le x

/-- Compute the two staircase moments from the shared profile for a band. -/
def stairOK (p : Profile) (b : Branch) : Bool :=
  let t := top p.index
  let js := jumps b.cap p.initial p.changes
  let bot := bottomValue b.cap p.initial p.changes
  js.all (fun z => z.1.le t) &&
    same ((t.mul bot).add (sumQ (js.map fun z => (t.tsub z.1).mul z.2))) b.integral &&
    same (sumQ (js.map Prod.snd)) b.variation

/-- Subtract one from the natural ceiling using only literal operations. -/
def beforeCeil (x : NQ) : ℕ := Nat.div (Nat.sub x.num 1) x.den

/-- The frozen arity on a row at the left endpoint of a cell. -/
def frozenArity (t a : NQ) (i : ℕ) : ℕ :=
  beforeCeil (((NQ.ofNat 1).add a).div (t.tsub (NQ.nsmul i a)))

/-- Check every frozen density in a cell and all three terminal quantities. -/
def frozenOK (p : Profile) (b : Branch) (c : Cell) : Bool :=
  let t := top p.index
  let last := Nat.sub c.rows 1
  let h := frozenArity t c.lo last
  let v := p.atArity h
  (NQ.nsmul last c.lo).le t &&
    same (sumQ ((List.range last).map fun i =>
      clipped b.cap (p.atArity (frozenArity t c.lo i)))) c.coeff &&
    same v.1 c.small && same v.2 c.large && same (reciprocal h) c.tail

/-- The finite arithmetic needed to identify an entire recorded branch. -/
def traceOK (p : Profile) (b : Branch) : Bool :=
  stairOK p b && b.cells.all (frozenOK p b)

end Erdos361.Certificates.BandsScalar
