module

public import Erdos361.Certificates.Kernel

/-!
# Finite rank certificates for the two window arguments

A quotient order `d` of `e` that does not divide the base modulus requires a total
projected rank of `(e + 1) / 2` if `d = e` and `(d - 1) / 2` otherwise. A witness
uses an initial segment of single ranks and then disjoint pairs from the ends of
the remaining interval. A self-pair pays for only half of a pair.
-/

@[expose] public section

namespace Erdos361.Certificates.Ranks

/-- The rank of a label prefix of size `j + 1` in a quotient of order `d`, less one. -/
def projection (e d j : ℕ) : ℕ := Nat.div (Nat.mul j d) e

/-- The rank threshold of the half-support in a quotient of order `d`. -/
def threshold (e d : ℕ) : ℕ :=
  cond (Nat.beq d e) (Nat.div (Nat.succ e) 2) (Nat.div (Nat.sub d 1) 2)

/-- The quotient orders that can still omit the target. -/
def quotients (modulus e : ℕ) : List ℕ :=
  (List.range' 1 e).filter fun d =>
    Nat.beq (Nat.mod e d) 0 && !Nat.beq (Nat.mod modulus d) 0

/-- Whether `h` copies of rank `j` reach every threshold. -/
def singleOK (ds : List ℕ) (e j h : ℕ) : Bool :=
  ds.all fun d => Nat.ble (threshold e d) (Nat.mul h (projection e d j))

/-- Whether ranks `j` and `k` together reach every threshold. -/
def pairOK (ds : List ℕ) (e j k : ℕ) : Bool :=
  ds.all fun d => Nat.ble (threshold e d) (Nat.add (projection e d j) (projection e d k))

/-- The repetitions proposed for rank `j`. A zero projection will be caught by
`singleOK` if that quotient has a positive threshold. -/
def repeats (ds : List ℕ) (e j : ℕ) : ℕ :=
  ds.foldl (fun h d =>
    let p := projection e d j
    max h (Nat.div (Nat.sub (Nat.add (threshold e d) p) 1) p)) 1

/-- The fraction of the budget paid by a single rank. -/
def singleCredit (ds : List ℕ) (e j : ℕ) : NQ :=
  let h := repeats ds e j
  cond (Nat.blt 0 h && singleOK ds e j h) (NQ.ofFrac 1 h) (NQ.ofNat 0)

/-- Sum of the single-rank credits of `length` ranks starting at `left`. -/
def singleCredits (ds : List ℕ) (e : ℕ) : ℕ → ℕ → NQ
  | _, 0 => NQ.ofNat 0
  | left, length + 1 =>
    NQ.add (singleCredit ds e left) (singleCredits ds e (Nat.succ left) length)

/-- The credit for `pairs` disjoint pairs, taken from the ends of the interval
of `length` ranks starting at `left`. -/
def pairCredits (ds : List ℕ) (e : ℕ) : ℕ → ℕ → ℕ → Option NQ
  | 0, _, _ => some (NQ.ofNat 0)
  | _ + 1, _, 0 => none
  | pairs + 1, left, 1 =>
    cond (Nat.beq pairs 0 && pairOK ds e left left) (some (NQ.ofFrac 1 2)) none
  | pairs + 1, left, length + 2 =>
    cond (pairOK ds e left (Nat.add left (Nat.succ length)))
      ((pairCredits ds e pairs (Nat.succ left) length).map (NQ.add (NQ.ofNat 1))) none

/-- The two counts describing the allocation of ranks to singletons and pairs. -/
structure Witness where
  /-- Number of ranks in the initial segment checked individually. -/
  singles : ℕ
  /-- Number of pairs, including the self-pair if used. -/
  pairs : ℕ

/-- The total fraction of the budget that the witness charges to ranks `1, …, m`. -/
def credit (modulus e m : ℕ) (w : Witness) : Option NQ :=
  let ds := quotients modulus e
  cond (Nat.ble w.singles m)
    ((pairCredits ds e w.pairs (Nat.succ w.singles) (Nat.sub m w.singles)).map
      (NQ.add (singleCredits ds e 1 w.singles))) none

/-- Test one affine comparison at a cutoff `c`, with budget `L` and zero-class charge `a`. -/
def capOK (e m : ℕ) (c L a bound weight : NQ) : Bool :=
  NQ.le (NQ.nsmul (Nat.succ m) c) (NQ.add (NQ.nsmul e bound) (NQ.add a (NQ.mul L weight)))

/-- The row 13 endpoint, normalized to cutoff one and budget `17 / 12`. -/
def row13OK (e m : ℕ) (w : Witness) : Bool :=
  match credit 30 e m w with
  | none => false
  | some weight => capOK e m (NQ.ofNat 1) (NQ.ofFrac 17 12) (NQ.ofNat 0)
      (NQ.ofFrac 95 396) weight

/-- The two endpoints of the row 10 rank comparison. -/
def row10OK (e m : ℕ) (w : Witness) : Bool :=
  match credit 6 e m w with
  | none => false
  | some weight =>
    capOK e m (NQ.ofFrac 9 22) (NQ.ofFrac 29 50) (NQ.ofFrac 2 25) (NQ.ofFrac 5 44) weight &&
    capOK e m (NQ.ofFrac 17 36) (NQ.ofFrac 29 50) (NQ.ofFrac 2 25) (NQ.ofFrac 5 36) weight

/-- Check every support size, starting at `m` and ending at `(e - 1) / 2`. -/
def witnessesOK (check : ℕ → ℕ → Witness → Bool) (e m : ℕ) : List Witness → Bool
  | [] => Nat.beq m (Nat.succ (Nat.div (Nat.sub e 1) 2))
  | w :: ws => check e m w && witnessesOK check e (Nat.succ m) ws

/-- Check consecutive odd orders, skipping orders that divide the base modulus. -/
def ordersOK (check : ℕ → ℕ → Witness → Bool) (modulus e : ℕ) : List (List Witness) → Bool
  | [] => true
  | ws :: tail =>
    (Nat.beq (Nat.mod modulus e) 0 || witnessesOK check e 0 ws) &&
      ordersOK check modulus (Nat.add e 2) tail

end Erdos361.Certificates.Ranks
