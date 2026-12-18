module

public import Erdos361.Certificates.RankHigh.Checker

/-! # Small-order certificates for the quarter bound -/

@[expose] public section

namespace Erdos361.Certificates.Order4

/-- One label and its hitting lengths for the target and the reflected support. -/
structure Entry where
  /-- The residue label. -/
  label : ℕ
  /-- The target hitting length. -/
  target : ℕ
  /-- The reflected-support hitting length. -/
  tail : ℕ

/-- A three-label support containing zero and its three eligible labels. -/
structure Support where
  /-- The smaller nonzero label. -/
  first : ℕ
  /-- The larger nonzero label. -/
  second : ℕ
  /-- The eligible nonzero labels with their hitting lengths. -/
  entries : Fin 3 → Entry

/-- The three labels of a support. -/
def Support.labels (C : Support) : List ℕ := [0, C.first, C.second]

/-- Reflection in the normalized target of order seven. -/
def reflect (r : ℕ) : ℕ := Nat.mod (Nat.sub 13 (Nat.mod r 7)) 7

/-- A sorted pair can extend zero to a support whose double omits six. -/
def admissible (r t : ℕ) : Bool :=
  Nat.blt 0 r && Nat.blt r t && Nat.blt t 7 &&
    [0, r, t].all fun i => [0, r, t].all fun j => !Nat.beq (Nat.mod (Nat.add i j) 7) 6

/-- A nonzero label stays outside the reflected support. -/
def eligible (C : Support) (r : ℕ) : Bool := Nat.blt 0 r && !(C.labels.contains (reflect r))

/-- Check the target, the reflected support and the early-charge length comparison. -/
def entryOK (C : Support) (x : Entry) : Bool :=
  Nat.blt 0 x.target && Nat.blt 0 x.tail && Nat.blt x.label 7 &&
    Nat.beq (Nat.mod (Nat.mul x.target x.label) 7) 6 &&
    C.labels.contains (reflect (Nat.mul x.tail x.label)) &&
    ((Nat.beq x.target 2 && Nat.beq x.tail 2) || Nat.ble (Nat.mul 4 x.tail) (Nat.mul 3 x.target))

/-- Check that the table lists exactly the eligible labels and their valid hitting lengths. -/
def supportOK (C : Support) : Bool :=
  admissible C.first C.second &&
    (List.range 7).all (fun r => Bool.beq (eligible C r)
      ((List.finRange 3).any fun i => Nat.beq (C.entries i).label r)) &&
    (List.finRange 3).all fun i => entryOK C (C.entries i)

/-- Close the order-seven census over the two nonzero labels. -/
def censusOK (data : Fin 4 → Support) : Bool :=
  (List.range 7).all (fun r => (List.range 7).all fun t =>
    !admissible r t || (List.finRange 4).any fun i =>
      Nat.beq (data i).first r && Nat.beq (data i).second t) &&
    (List.finRange 4).all fun i => supportOK (data i)

/-- Check that the three entries of each support have distinct labels. -/
def distinctOK (data : Fin 4 → Support) : Bool :=
  (List.finRange 4).all fun k => (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
    Nat.beq i.val j.val || !Nat.beq ((data k).entries i).label ((data k).entries j).label

/-- Check the complementary tail label of a pair of eligible labels. -/
def latePairOK (C : Support) (i j : Fin 3) : Bool :=
  C.labels.contains (reflect (Nat.add (C.entries i).label (C.entries j).label))

end Erdos361.Certificates.Order4
