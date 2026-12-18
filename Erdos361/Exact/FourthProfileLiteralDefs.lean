module

public import Erdos361.Certificates.LiteralConductor.Checker

/-! # Equality tests for the literal conductor certificates -/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

open Dense.Kernel (load sum)

/-- If this row is tight, the full label generates every multiple of nine. -/
def generatesNine (d : ℕ) (t : Term) : Bool :=
  match t.kind, t.word with
  | .site, [r] => Nat.blt 0 t.weight &&
      (List.range d).any (fun k => Nat.beq (Nat.mod (Nat.mul k r) d) (Nat.mod 9 d))
  | _, _ => false

/-- Strict total cost and overcharging a positive label both exclude equality. -/
def literalTight (d : ℕ) (c : Cert) : Bool :=
  Nat.blt (sum (c.terms.map fun t => Nat.mul t.weight (t.cap d))) (Nat.mul (Nat.mul 4 d) c.scale) ||
    c.terms.any (generatesNine d) ||
    c.support.any (fun r => Nat.blt c.scale (load r c.words))

end Erdos361.Certificates.LiteralConductor
