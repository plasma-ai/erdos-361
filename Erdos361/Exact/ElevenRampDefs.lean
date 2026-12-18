module

public import Erdos361.Reciprocal.Lower
public import Mathlib.Data.Nat.ModEq

/-!
# Residue classes for the ramp modulo eleven

With target 10v, class j consists of the terms congruent to jv.
The excess counts the class relative to the sites strictly above jv.
-/

@[expose] public section

namespace Erdos361.Reciprocal

def elevenClass (A : Finset ℕ) (v j : ℕ) : Finset ℕ :=
  A.filter (fun y => y ≡ j * v [MOD 11])

def elevenExcess (A : Finset ℕ) (v M j : ℕ) : ℤ :=
  ((elevenClass A v j).card : ℤ) - (((M - j * v) / 11 : ℕ) : ℤ)

end Erdos361.Reciprocal
