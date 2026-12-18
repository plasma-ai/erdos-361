module

public import Mathlib.Data.ZMod.Basic

/-! # Unit normalization of the bounded target labels in the Row 17 dense prefix -/

@[expose] public section

namespace Erdos361.Certificates.Row17DenseNormalize

/-- A candidate unit sends the target to its gcd representative. -/
def unitOK (d b u : ℕ) : Bool :=
  (u.gcd d == 1) && (u * b % d == d.gcd b)

/-- At each of the fourteen candidate orders, every nonzero target label has a witness. -/
def dataOK : Bool :=
  (List.range' 7 14).all fun d => (List.range' 1 (d - 1)).all fun b =>
    (List.range d).any (unitOK d b)

end Erdos361.Certificates.Row17DenseNormalize
