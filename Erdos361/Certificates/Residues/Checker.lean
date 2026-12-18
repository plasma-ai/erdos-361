module

public import Erdos361.Certificates.Dense.Checker
public import Mathlib.Data.List.Sublists

/-!
# Short-prefix residue certificates for row 10

Each certificate weights two kinds of target words. A conductor word caps the
sum of its nonzero widths. A hole word caps the sum with two further zero-class
widths. All widths are at most the cutoff, so one site bound per class pays for
the remaining load. The total is an affine expression in the cutoff, checked
at both ends of the strip.
-/

@[expose] public section

namespace Erdos361.Certificates.Residues

/-- One target word and the numerator of its weight in the dual certificate. -/
structure Term where
  /-- Whether the word charges the zero class twice. -/
  holes : Bool
  /-- The nonzero labels of the word, with repetition. -/
  word : List ℕ
  /-- The numerator of the nonnegative multiplier. -/
  weight : ℕ

/-- A word certificate for one support. -/
structure Cert where
  /-- The admissible nonzero support, in order of increasing labels. -/
  support : List ℕ
  /-- The positive common denominator of the multipliers. -/
  scale : ℕ
  /-- The weighted target words. -/
  terms : List Term

/-- The labels of a conductor word or a hole word, including the zero-class charges. -/
def Term.labels (t : Term) : List ℕ := cond t.holes (0 :: 0 :: t.word) t.word

/-- The candidate nonzero residue labels in a quotient, omitting the target. -/
def labels (d b : ℕ) : List ℕ :=
  (List.range' 1 (Nat.sub d 1)).filter fun r => !Nat.beq r b

/-- The labels of an admissible support do not hit the target in pairs. -/
def pairsMiss (d b : ℕ) (E : List ℕ) : Bool :=
  E.all fun r => E.all fun s => !Nat.beq (Nat.mod (Nat.add r s) d) b

/-- Enumerate the admissible supports of one size in the quotient. -/
def level (d b n : ℕ) : List (List ℕ) :=
  (((labels d b).sublistsLen n).reverse).filter (pairsMiss d b)

/-- The possible supports, collected by increasing size. -/
def supports (d b : ℕ) : List (List ℕ) := (List.range d).flatMap (level d b)

/-- The strip endpoints and their row 10 ramp values. -/
def endpoints (strip : ℕ) : (NQ × NQ) × (NQ × NQ) :=
  match strip with
  | 0 => ((NQ.ofFrac 53 144, NQ.ofFrac 7 72), (NQ.ofFrac 3 8, NQ.ofFrac 1 10))
  | 1 => ((NQ.ofFrac 3 8, NQ.ofFrac 1 10), (NQ.ofFrac 2 5, NQ.ofFrac 11 100))
  | _ => ((NQ.ofFrac 2 5, NQ.ofFrac 11 100), (NQ.ofFrac 9 22, NQ.ofFrac 5 44))

/-- The slope of the bound on the sum of the widths in a term. -/
def slope (d strip : ℕ) (t : Term) : ℕ :=
  cond t.holes (Nat.add t.word.length 2)
    (cond (Nat.beq d 4 && Nat.blt 0 strip) (Nat.sub t.word.length 2) t.word.length)

/-- The nonnegative subtracted constant of the bound on the widths in a term. -/
def constant (d strip : ℕ) (t : Term) : NQ :=
  cond t.holes (NQ.ofNat 1)
    (cond (Nat.beq d 4) (cond (Nat.beq strip 0) (NQ.ofFrac 3 4) (NQ.ofNat 0))
      (cond (Nat.beq d 5) (NQ.ofFrac 19 22) (NQ.ofFrac (Nat.add d 54) 66)))

/-- The weighted word terms in the format of the common word-load kernel. -/
def Cert.words (c : Cert) : List (List ℕ × ℕ) := c.terms.map fun t => (t.labels, t.weight)

/-- The weight numerator of the site bound needed after the word terms. -/
def Cert.filler (c : Cert) (r : ℕ) : ℕ := Nat.sub c.scale (Dense.Kernel.load r c.words)

/-- The slope of the sum of the word bounds and the filler bounds. -/
def totalSlope (d strip : ℕ) (c : Cert) : ℕ :=
  Nat.add (Dense.Kernel.sum (c.terms.map fun t => Nat.mul t.weight (slope d strip t)))
    (Dense.Kernel.sum ((0 :: c.support).map c.filler))

/-- The constant subtracted from the sum of the bounds. -/
def totalConstant (d strip : ℕ) : List Term → NQ
  | [] => NQ.ofNat 0
  | t :: ts => NQ.add (NQ.nsmul t.weight (constant d strip t)) (totalConstant d strip ts)

/-- The proposed dual bound at one endpoint of the strip. -/
def endpointOK (d strip : ℕ) (c : Cert) (p : NQ × NQ) : Bool :=
  NQ.le (NQ.nsmul (totalSlope d strip c) p.1)
    (NQ.add (NQ.nsmul (Nat.mul c.scale d) p.2) (totalConstant d strip c.terms))

/-- A certificate is valid when every term hits the target and the endpoint bounds pass. -/
def certOK (d b strip : ℕ) (c : Cert) : Bool :=
  Nat.blt 0 c.scale &&
    c.terms.all (fun t => Nat.ble 2 t.word.length && t.word.all (fun r =>
      Nat.blt 0 r && Dense.Kernel.mem r c.support) &&
      Nat.beq (Nat.mod (Dense.Kernel.sum t.word) d) b) &&
    endpointOK d strip c (endpoints strip).1 && endpointOK d strip c (endpoints strip).2

/-- Check both coverage by support levels and the dual certificate of each support. -/
def stripOK (d b strip : ℕ) (cs : List Cert) : Bool :=
  cs.map Cert.support == supports d b && cs.all (certOK d b strip)

end Erdos361.Certificates.Residues
