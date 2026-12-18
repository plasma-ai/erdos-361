module

public import Erdos361.Certificates.RankHigh.Checker

/-! # The low P8 mesh and its order-nine checks -/

@[expose] public section

namespace Erdos361.Certificates.P8Low

/-- A list of labels omits three in its doubled sum. -/
def omitsDouble (support : List ℕ) : Bool :=
  support.all fun x => support.all fun y => !Nat.beq ((x + y) % 9) 3

/-- Each admissible positive triple extends zero to a listed support. -/
def supportClosure (data : List (List ℕ)) : Bool :=
  (List.range 9).all fun r => (List.range 9).all fun t => (List.range 9).all fun u =>
    !(Nat.blt 0 r && Nat.blt 0 t && Nat.blt 0 u &&
      !Nat.beq r t && !Nat.beq r u && !Nat.beq t u && omitsDouble [0, r, t, u]) ||
    data.any fun C => [0, r, t, u].all C.contains && C.all [0, r, t, u].contains

/-- One support and two nonzero labels together hit three. -/
def hitTwo (support : List ℕ) (r t : ℕ) : Bool :=
  support.any fun c => [0, r, t].any fun x => [0, r, t].any fun y =>
    Nat.beq ((c + x + y) % 9) 3

/-- Check the word for each pair of distinct new nonzero labels. -/
def supportHits (data : List (List ℕ)) : Bool :=
  data.all fun C => (List.range 9).all fun r => (List.range 9).all fun t =>
    !(Nat.blt 0 r && Nat.blt 0 t && !Nat.beq r t) || hitTwo C r t

/-- Each nonzero label has a word reaching three within six copies. -/
def directHits (hits : List ℕ) : Bool :=
  Nat.beq hits.length 8 && (List.range 8).all fun i =>
    let h := hits[i]?.getD 0
    Nat.blt 0 h && Nat.ble h 6 && Nat.beq ((h * (i + 1)) % 9) 3

end Erdos361.Certificates.P8Low
