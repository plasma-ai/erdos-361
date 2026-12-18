module

public import Erdos361.Certificates.A15Powers.Supports

/-! # Level and width checker for the exceptional power quotients -/

@[expose] public section

namespace Erdos361.Certificates.A15Powers

/-- A floor witness `(h,m)` and an optional symmetric-center arity `k`. Zero `h`
uses the least scale. Zero `k` uses packing. -/
structure Choice where
  /-- The power supplying the complementary tail. -/
  h : ℕ
  /-- The number of copies of the label complemented by the tail. -/
  m : ℕ
  /-- The arity used for the symmetric bound, or zero for packing. -/
  k : ℕ
  deriving Inhabited

/-- The rational floor selected by a width witness. -/
def floorValue (g : Gate) (c : Choice) : NQ :=
  cond (Nat.beq c.h 0) g.scaleLo (NQ.divNat (NQ.tsub (NQ.ofNat 1) (height g c.h)) c.m)

/-- The arithmetic cap selected by a width witness. -/
def widthValue (g : Gate) (c : Choice) : NQ :=
  let f := floorValue g c
  let center := NQ.ofFrac 1 c.k
  cond (Nat.beq c.k 0) (NQ.tsub g.cutoff f)
    (NQ.max (NQ.tsub g.cutoff center) (NQ.tsub center f))

/-- Check the validity of a width witness using quotient sums and arities. -/
def choiceOK (g : Gate) (core : List ℕ) (r : ℕ) (c : Choice) : Bool :=
  (Nat.beq c.h 0 ||
    (Nat.ble 2 c.h && Nat.ble c.h g.tailLimit && Nat.ble 1 c.m && Nat.ble c.m g.order &&
      (power g.order core c.h).contains (complement g c.m r))) &&
  (Nat.beq c.k 0 ||
    (Nat.ble 2 c.k && Nat.ble c.k g.order &&
      Nat.beq (Nat.mod (Nat.mul c.k r) g.order) g.target))

/-- Add the selected width caps in the kernel arithmetic. -/
def widthSum (g : Gate) : List Choice → NQ
  | [] => NQ.ofNat 0
  | c :: cs => NQ.add (widthValue g c) (widthSum g cs)

/-- The rank-three support level, in increasing order of its two nonzero labels. -/
def cores (g : Gate) : List (ℕ × ℕ) :=
  (List.range' 1 (g.order - 1)).flatMap fun x =>
    ((List.range' (x + 1) (g.order - (x + 1))).filter fun y => coreOK g x y).map (x, ·)

/-- The width check for one support. -/
def supportScoreOK (g : Gate) (core : List ℕ) (cs : List Choice) : Bool :=
  Nat.beq cs.length g.order &&
    ((List.range g.order).zip cs).all (fun (r, c) => choiceOK g core r c) &&
    NQ.le (widthSum g cs) g.total

/-- The width check for one normalized rank-three support. -/
def scoreOK (g : Gate) (x y : ℕ) (cs : List Choice) : Bool := supportScoreOK g [0, x, y] cs

/-- The certificate contains exactly the surviving level, with a bound for every support. -/
def certificateOK (g : Gate) (rows : List ((ℕ × ℕ) × List Choice)) : Bool :=
  rows.map Prod.fst == cores g && rows.all (fun (xy, cs) => scoreOK g xy.1 xy.2 cs)

end Erdos361.Certificates.A15Powers
