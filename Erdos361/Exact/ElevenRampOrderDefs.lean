module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card

/-! # Residue classes for the ramp modulo eleven -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The terms of the prefix in one residue class. -/
def elevenOrderClass (A : Finset ℕ) (z : ZMod 11) : Finset ℕ :=
  A.filter fun x => (x : ZMod 11) = z

/-- The nonzero classes with enough terms for ten distinct choices. -/
def elevenRich (A : Finset ℕ) : Finset (ZMod 11) :=
  Finset.univ.filter fun z => z ≠ 0 ∧ 10 ≤ (elevenOrderClass A z).card

end Erdos361.Reciprocal
