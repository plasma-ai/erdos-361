module

public import Erdos361.Certificates.Kernel

/-! # The odd step of anchor A1 with two windows: the checker

A rectangle bounds the scale `a` of the least positive member by `[l, r]` and the scale of the
largest member of the short prefix by `[b, t]`. The prefix through `c = 67/220` is cut into
segments; for each parity a segment names an exclusion that covers it (`kind` `0` to `3`) or
allows that parity (`kind` `4`). The exclusions are: no member below `l`; no member in the gap
`(t, c - r)`; no even member below `c - r`; and the Lev exclusion of arity `h` with `k` copies,
the segment `[(1 - E)/k, (1 - D)/k]` with `D = h r + 2t - 18/55` and `E = (h - 2) b + 18/55`. The
allowed parities bound the prefix mass by half their total length, which must be at most `3/55`.
-/

@[expose] public section

namespace Erdos361.Certificates.TwoOddStep

/-- A reason that a parity has no members on a segment, or that it is allowed. -/
structure Reason where
  /-- `0` below `l`, `1` the gap, `2` even below `c - r`, `3` Lev, `4` allowed. -/
  kind : ℕ
  /-- The Lev arity. -/
  h : ℕ
  /-- The Lev number of copies. -/
  k : ℕ

/-- A segment ending at `right`, with a reason for each parity. -/
structure Seg where
  /-- The right endpoint. -/
  right : NQ
  /-- The reason for the even parity. -/
  even : Reason
  /-- The reason for the odd parity. -/
  odd : Reason

/-- A rectangle of the scales of the least member and of the largest short-prefix member. -/
structure Rect where
  /-- The least scale of the least member. -/
  l : NQ
  /-- The greatest scale of the least member. -/
  r : NQ
  /-- The least scale of the largest short-prefix member. -/
  b : NQ
  /-- The greatest scale of the largest short-prefix member. -/
  t : NQ

/-- The cutoff `67/220`. -/
def cut : NQ := ⟨67, 219⟩

/-- The target bound `3/55`. -/
def mu : NQ := ⟨3, 54⟩

/-- The Lev offset `18/55`. -/
def lev : NQ := ⟨18, 54⟩

/-- One. -/
def one : NQ := ⟨1, 0⟩

/-- `h r + 2t`. -/
def levTop (R : Rect) (h : ℕ) : NQ := NQ.add (NQ.nsmul h R.r) (NQ.nsmul 2 R.t)

/-- `E = (h - 2) b + 18/55`. -/
def levHigh (R : Rect) (h : ℕ) : NQ := NQ.add (NQ.nsmul (Nat.sub h 2) R.b) lev

/-- Check a reason for parity `p` on the segment `[u, v]`. -/
def reasonOK (R : Rect) (u v : NQ) (p : ℕ) (x : Reason) : Bool :=
  (Nat.beq x.kind 0 && NQ.le v R.l) ||
  (Nat.beq x.kind 1 && NQ.le R.t u && NQ.le v (NQ.tsub cut R.r) && NQ.le R.r cut) ||
  (Nat.beq x.kind 2 && Nat.beq p 0 && NQ.le v (NQ.tsub cut R.r) && NQ.le R.r cut) ||
  (Nat.beq x.kind 3 && Nat.ble 2 x.h && Nat.ble 1 x.k &&
    Nat.beq (Nat.mod (Nat.add (Nat.mul x.k p) x.h) 2) 0 && NQ.le lev (levTop R x.h) &&
    NQ.le (NQ.tsub (levTop R x.h) lev) one &&
    NQ.le (NQ.divNat (NQ.tsub one (levHigh R x.h)) x.k) u &&
    NQ.le v (NQ.divNat (NQ.tsub one (NQ.tsub (levTop R x.h) lev)) x.k)) ||
  Nat.beq x.kind 4

/-- The number of allowed parities of a segment. -/
def allowedCount (s : Seg) : ℕ :=
  Nat.add (cond (Nat.beq s.even.kind 4) 1 0) (cond (Nat.beq s.odd.kind 4) 1 0)

/-- Check the segments from `prev` with the allowed length `acc` so far. -/
def segsFrom (R : Rect) : NQ → NQ → List Seg → Bool
  | prev, acc, [] => NQ.le prev cut && NQ.le cut prev && NQ.le acc mu
  | prev, acc, s :: rest => NQ.le prev s.right && reasonOK R prev s.right 0 s.even &&
      reasonOK R prev s.right 1 s.odd &&
      segsFrom R s.right
        (NQ.add acc (NQ.nsmul (allowedCount s) (NQ.divNat (NQ.tsub s.right prev) 2))) rest

/-- Check the segments of a rectangle from `0` to `c`. -/
def segsOK (R : Rect) (segs : List Seg) : Bool := segsFrom R ⟨0, 0⟩ ⟨0, 0⟩ segs

end Erdos361.Certificates.TwoOddStep
