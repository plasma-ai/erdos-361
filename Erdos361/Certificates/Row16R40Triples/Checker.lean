module

public import Erdos361.Certificates.Dense.Checker

/-! # The small exceptional triple supports for Row 16 -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Triples

/-- The normalized order and target pairs in the small triple census. -/
def orders : List (ℕ × ℕ) := [(8, 4), (11, 1), (14, 2), (17, 1)]

/-- The supports of `k` nonzero labels whose triple, after adjoining zero, misses the target. -/
def level (d b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => Dense.Kernel.grow d b (level d b k)

/-- The normalized target is reached by two supported labels and `h` copies of `r`. -/
def hitOK (d b : ℕ) (C : List ℕ) (h r : ℕ) : Bool :=
  C.any fun i => C.any fun j => (i + j + h * r) % d == b

/-- Least positive arity reaching the target with two tail labels, or zero if none. -/
def firstHit (d b : ℕ) (C : List ℕ) (r : ℕ) : ℕ :=
  ((List.range' 1 d).find? (fun h => hitOK d b C h r)).getD 0

/-- The consequent physical width above the forced minimum of a label. -/
def width (u : NQ) (h : ℕ) : NQ :=
  if h = 0 then u else u.tsub ((NQ.ofNat 1).tsub ((NQ.ofNat 2).mul u) |>.mul (NQ.ofFrac 1 h))

/-- The sum of the physical width bounds. -/
def score (d b : ℕ) (C : List ℕ) (u : NQ) : NQ :=
  (C.map fun r => width u (firstHit d b C r)).foldr NQ.add (NQ.ofNat 0)

/-- The normalized support is the full complement of its reflected double and has a strict
width margin on the given cutoff block. -/
def supportOK (d b : ℕ) (C : List ℕ) (l u : NQ) : Bool :=
  (List.range d).all (fun r => C.contains r || hitOK d b C 1 r) &&
    (score d b C u).lt ((NQ.ofFrac d 7).mul (((NQ.ofNat 2).mul l).tsub (NQ.ofFrac 1 6)))

/-- Validate all supports at the saturated size for one order and cutoff block. -/
def orderOK (d b : ℕ) (l u : NQ) : Bool :=
  (level d b ((d + 1) / 3 - 1)).all (fun E => supportOK d b (0 :: E) l u)

/-- The sixteen adjacent cutoff blocks. -/
def blocks (knots : List NQ) : List (NQ × NQ) := knots.zip knots.tail

/-- Check the entire four-order census on every cutoff block. -/
def allOK (knots : List NQ) : Bool :=
  orders.all fun p => (level p.1 p.2 ((p.1 + 1) / 3 - 1)).all fun E =>
    (blocks knots).all fun block => supportOK p.1 p.2 (0 :: E) block.1 block.2

end Erdos361.Certificates.Row16R40Triples
