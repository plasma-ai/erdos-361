module

public import Mathlib.Computability.Partrec
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Floor
import Mathlib.Computability.Primrec.List

/-!
# Rational codes for the computable gcd table

These codes keep the inputs and outputs in types with primitive recursive
encodings. The table uses nonnegative values because it samples normalized
maxima.
-/

@[expose] public section

namespace Erdos361

/-- A nonnegative rational is encoded by its numerator and its denominator minus one. -/
abbrev NonnegRatCode := ℕ × ℕ

/-- Decode a nonnegative rational. -/
def NonnegRatCode.decode (q : NonnegRatCode) : ℚ :=
  (q.1 : ℚ) / ((q.2 : ℚ) + 1)

/-- Codes for a rational parameter and tolerance. -/
abbrev ComputedTableInput := NonnegRatCode × NonnegRatCode

/-- The period, cutoff, and list of entries in a computed table. -/
abbrev ComputedTableOutput := ℕ × ℕ × List NonnegRatCode

/-- Read a table entry at a gcd index. -/
def computedTableAt (table : List NonnegRatCode) (g : ℕ) : ℚ :=
  (table[g]?.getD (0, 0)).decode

/-- Natural exponentiation is primitive recursive. -/
theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  apply Primrec₂.nat_iff.mpr
  simpa using Nat.Primrec.succ.comp Nat.Primrec.pow

/-- Natural factorial is primitive recursive. -/
theorem primrec_nat_factorial : Primrec Nat.factorial := by
  apply (Primrec.nat_rec₁ 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, Nat.factorial_succ]

end Erdos361
