module

public import Erdos361.Certificates.Dense.Checker
public import Mathlib.Data.List.Sublists

/-! # Kernel checks for the upper-cutoff conductor duals -/

@[expose] public section

namespace Erdos361.Certificates.T1Conductor

/-- The right cutoff, maximum conductor height, and mass bound for a strip. -/
structure Gate where
  left : NQ
  cutoff : NQ
  ceiling : NQ
  bound : NQ

/-- A weighted target word of either the minimum or the hole type. -/
structure Term where
  holes : Bool
  word : List ℕ
  weight : ℕ

/-- One dual, with all weights given in units of a common denominator. -/
structure Dual where
  scale : ℕ
  terms : List Term

/-- The alternative duals attached to one increasing list of labels. -/
structure Entry where
  support : List ℕ
  duals : List Dual

/-- Labels available to the support, excluding zero and the omitted target. -/
def labels (e b : ℕ) : List ℕ :=
  (List.range' 1 (Nat.sub e 1)).filter fun r => !Nat.beq r b

/-- All increasing supports of a given size in the fixed label set. -/
def level (e b k : ℕ) : List (List ℕ) := ((labels e b).sublistsLen k).reverse

/-- The labels charged by a term, including a zero slot in the holes row. -/
def Term.labels (t : Term) : List ℕ := cond t.holes (0 :: t.word) t.word

/-- The cutoff coefficient of a term before applying its weight. -/
def Term.slope (t : Term) : ℕ :=
  if t.holes then if 3 ≤ t.word.length then Nat.succ t.word.length else 1 else t.word.length

/-- The conductor coefficient of a term before applying its weight. -/
def Term.ceilingCoeff (t : Term) : ℕ := if t.holes then 0 else 1

/-- The constant subtracted from a term's upper bound. -/
def Term.charge (t : Term) : ℕ := if t.holes && Nat.blt t.word.length 3 then 0 else 1

/-- The total load on one class before adding the individual site cap. -/
def Dual.load (d : Dual) (r : ℕ) : ℕ :=
  Dense.Kernel.sum (d.terms.map fun t => Nat.mul t.weight (Dense.Kernel.count r t.labels))

/-- The weight of the site cap used to cover the residual load. -/
def Dual.filler (d : Dual) (r : ℕ) : ℕ := Nat.sub d.scale (d.load r)

/-- The weighted cutoff coefficient, including the site caps. -/
def Dual.slope (d : Dual) (support : List ℕ) : ℕ :=
  Nat.add (Dense.Kernel.sum (d.terms.map fun t => Nat.mul t.weight t.slope))
    (Dense.Kernel.sum ((0 :: support).map d.filler))

/-- The weighted conductor coefficient. -/
def Dual.ceilingCoeff (d : Dual) : ℕ :=
  Dense.Kernel.sum (d.terms.map fun t => Nat.mul t.weight t.ceilingCoeff)

/-- The total amount subtracted from the weighted upper bound. -/
def Dual.charge (d : Dual) : ℕ :=
  Dense.Kernel.sum (d.terms.map fun t => Nat.mul t.weight t.charge)

/-- Check the denominator, word lengths, support and residues of a dual. -/
def dualOK (e b : ℕ) (support : List ℕ) (d : Dual) : Bool :=
  Nat.blt 0 d.scale && d.terms.all fun t =>
    Nat.ble 2 t.word.length && Nat.blt 0 t.weight &&
      t.word.all (fun r => Dense.Kernel.mem r support) &&
      Nat.beq (Dense.Kernel.sum t.word % e) b

/-- Check the exact weighted bound at the gate. -/
def boundOK (e : ℕ) (g : Gate) (support : List ℕ) (d : Dual) : Bool :=
  NQ.le (NQ.add (NQ.nsmul (d.slope support) g.cutoff) (NQ.nsmul d.ceilingCoeff g.ceiling))
    (NQ.add (NQ.nsmul (Nat.mul d.scale e) g.bound) (NQ.ofNat d.charge))

/-- Check all alternatives once, then check that every gate has a valid dual bound. -/
def entryOK (e b : ℕ) (gates : List Gate) (entry : Entry) : Bool :=
  entry.duals.all (dualOK e b entry.support) &&
    gates.all fun g => entry.duals.any (boundOK e g entry.support)

/-- Check the supports and duals of one support level. -/
def levelOK (e b k : ℕ) (gates : List Gate) (entries : List Entry) : Bool :=
  entries.map Entry.support == level e b k && entries.all (entryOK e b gates)

end Erdos361.Certificates.T1Conductor
