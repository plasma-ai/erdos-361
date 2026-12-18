module

public import Erdos361.Certificates.Row17Dense.Checker

/-! # Exact dual checks for the late retained-prefix orders -/

@[expose] public section

namespace Erdos361.Certificates.Row16FloorRetained

open Dense.Kernel (mem load sum)
open Row17Dense.Kernel (level)

/-- A finite packing of target words with nonnegative integral weights. -/
structure Packing where
  scale : ℕ
  words : List (List ℕ × ℕ)

/-- The highest cutoff enforces three-slot omission precisely at these two orders. -/
def tripleRequired (d : ℕ) : Bool := d == 13 || d == 14

/-- Test target omission in all triples once the pair omission is known. -/
def tripleOK (d b : ℕ) (E : List ℕ) : Bool :=
  (0 :: E).all fun x => (0 :: E).all fun y => (0 :: E).all fun z =>
    !((x + y + z) % d == b)

/-- All supports in the exact regular order supplied by pair-omitting levels. -/
def eligible (d b : ℕ) : List (List ℕ) :=
  ((List.range d).flatMap (level d b)).filter fun E => !tripleRequired d || tripleOK d b E

/-- The word is the extra class-seven cost used only at order fourteen. -/
def exceptionalWord (d : ℕ) (w : List ℕ) : Bool := d == 14 && w == [7]

/-- The word's required normalized physical cost. -/
def wordBudget (d : ℕ) (w : List ℕ) : NQ :=
  if exceptionalWord d w then NQ.ofFrac 1 14
  else (NQ.ofNat 1).tsub (NQ.ofFrac 3 (5 * d))

/-- Total certified lower cost after dividing by the common weight scale. -/
def penalty (d : ℕ) (p : Packing) : NQ :=
  ((p.words.map fun (w : List ℕ × ℕ) => NQ.nsmul w.2 (wordBudget d w.1)).foldr NQ.add
    (NQ.ofNat 0)).divNat p.scale

/-- The physical width upper is below the ramp at an endpoint. -/
def endpointOK (d k : ℕ) (g s : NQ) : Bool :=
  ((NQ.nsmul (k + 1) s).add (NQ.ofFrac d 42)).lt
    (((NQ.ofFrac (2 * d) 7).mul s).add g)

/-- Valid word weights, unit label load, and both affine endpoint comparisons. -/
def packingOK (d b : ℕ) (E : List ℕ) (p : Packing) : Bool :=
  (0 < p.scale) &&
    p.words.all (fun w => (w.1.all fun r => mem r E) &&
      (exceptionalWord d w.1 || (sum w.1 % d == b))) &&
    E.all (fun r => load r p.words ≤ p.scale) &&
    endpointOK d E.length (penalty d p) (NQ.ofFrac 8 27) &&
    endpointOK d E.length (penalty d p) (NQ.ofFrac 19 60)

/-- Check every support and reject missing or extra packing entries. -/
def checkRows (d b : ℕ) : List (List ℕ) → List Packing → Bool
  | [], [] => true
  | E :: more, p :: rest => packingOK d b E p && checkRows d b more rest
  | _, _ => false

end Erdos361.Certificates.Row16FloorRetained
