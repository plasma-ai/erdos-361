module

public import Erdos361.Reciprocal.Lower
public import Mathlib.Data.Nat.ModEq

/-!
# Residue classes for the ramp modulo thirteen

With target 12v, class j consists of the terms congruent to jv.
The excess counts the class relative to the sites strictly above jv.
-/

@[expose] public section

namespace Erdos361.Reciprocal

def fifthThirteenClass (A : Finset ℕ) (v j : ℕ) : Finset ℕ :=
  A.filter (fun y => y ≡ j * v [MOD 13])

def fifthThirteenExcess (A : Finset ℕ) (v M j : ℕ) : ℤ :=
  ((fifthThirteenClass A v j).card : ℤ) - (((M - j * v) / 13 : ℕ) : ℤ)

/-- Four ones and four twos give the short-prefix inequality. -/
def FifthThirteenPartsLow (e : ℕ → ℤ) : Prop :=
  4 * (e 1 + e 2) ≤ 19

/-- The seven partitions of twelve needed at the higher cutoff. -/
def FifthThirteenPartsHigh (e : ℕ → ℤ) : Prop :=
  e 1 + e 2 + e 9 ≤ 2 ∧ e 3 + e 9 ≤ 1 ∧ e 1 + e 3 + e 8 ≤ 2 ∧
    e 4 + e 8 ≤ 1 ∧ e 5 + e 7 ≤ 1 ∧ e 2 + e 4 + e 6 ≤ 2 ∧ 2 * e 6 ≤ 2

end Erdos361.Reciprocal
