module

public import Erdos361.UpperBound.Anchors.A15.ContractedRank
import Mathlib.Data.List.Sublists

/-! # Integer width checks for exceptional doubled quotients -/

@[expose] public section

open scoped List

namespace Erdos361.A15

/-- A common width denominator, divisible by each relevant multiplicity through 19. -/
def exceptionalWidthScale : ℕ := 17925027120000

/-- The anchor cutoff in the common denominator. -/
def exceptionalCutoffUnits : ℕ := 5360048694000

/-- The lower bound on the minimum scale in the common denominator. -/
def exceptionalMinimumUnits : ℕ := 483975732240

/-- The complementary budget in the common denominator. -/
def exceptionalBudgetUnits : ℕ := 9446489292240

/-- The anchor benchmark in the common denominator. -/
def exceptionalCapUnits : ℕ := 960269310000

/-- Test whether a word with residue `x` has its complementary label in the tail. -/
def exceptionalTailHit (e b : ℕ) (T : List ℕ) (x : ℕ) : Bool :=
  T.any fun t => Nat.beq (Nat.mod (Nat.add x t) e) b

/-- The first positive multiplicity from the label that meets the tail. -/
def exceptionalTailMultiplicity (e b : ℕ) (T : List ℕ) (r : ℕ) : ℕ :=
  ((List.range' 1 e).find? fun h => exceptionalTailHit e b T (Nat.mul h r)).getD 0

/-- The first pure target hit whose reciprocal may be inside the prefix. -/
def exceptionalPureMultiplicity (e b r : ℕ) : ℕ :=
  ((List.range' 4 (e - 3)).find? fun h => Nat.beq (Nat.mod (Nat.mul h r) e) b).getD 0

/-- The basic minimum and the repeated-tail first-height floor together. -/
def exceptionalFloor (e b : ℕ) (T : List ℕ) (r : ℕ) : ℕ :=
  max exceptionalMinimumUnits (Nat.div exceptionalBudgetUnits (exceptionalTailMultiplicity e b T r))

/-- An occupied label whose pair reaches the tail loses the complementary word budget. -/
def exceptionalPairWidth : ℕ := Nat.sub (Nat.mul 2 exceptionalCutoffUnits) exceptionalBudgetUnits

/-- Pure target reflection cuts the label width about the relevant reciprocal. -/
def exceptionalPureWidth (e b r floor : ℕ) : ℕ :=
  let h := exceptionalPureMultiplicity e b r
  let reciprocal := Nat.div exceptionalWidthScale h
  if h = 0 then Nat.sub exceptionalCutoffUnits floor
  else max (Nat.sub exceptionalCutoffUnits reciprocal) (Nat.sub reciprocal floor)

/-- Combine the available bounds on an occupied label. -/
def exceptionalLabelWidth (e b : ℕ) (T E : List ℕ) (r : ℕ) : ℕ :=
  let floor := exceptionalFloor e b T r
  let w := min (Nat.sub exceptionalCutoffUnits floor) (exceptionalPureWidth e b r floor)
  if E.any (fun s => exceptionalTailHit e b T (Nat.add r s)) then min w exceptionalPairWidth else w

/-- Possible prefix labels excluding zero and the reflected tail. -/
def exceptionalAllowed (e b : ℕ) (T : List ℕ) : List ℕ :=
  (List.range' 1 (e - 1)).filter fun r => !exceptionalTailHit e b T r

/-- Test the saturated tail rank, the inclusion of zero, and target omission. -/
def exceptionalTailValid (e b : ℕ) (T : List ℕ) : Bool :=
  T.contains 0 && Nat.beq (Nat.add (Nat.mul 2 T.length) 1) e &&
    T.all (fun r => !exceptionalTailHit e b T r)

/-- Enumerate sublists by direct list recursion for the kernel checker. -/
def exceptionalSubsets : List ℕ → List (List ℕ)
  | [] => [[]]
  | r :: rs =>
    let rest := exceptionalSubsets rs
    rest ++ rest.map (r :: ·)

/-- The nonzero width sum and the zero-class term. -/
def exceptionalWidthTotal (e b : ℕ) (T E : List ℕ) : ℕ :=
  Nat.add (Nat.sub exceptionalCutoffUnits exceptionalMinimumUnits)
    (E.map (exceptionalLabelWidth e b T E)).sum

/-- Check each support's width budget or mark it for a separate physical argument. -/
def checkExceptionalDoubledTargetWith (e b : ℕ) (alternative : List ℕ → List ℕ → Bool) : Bool :=
  ((exceptionalSubsets (List.range e)).filter (exceptionalTailValid e b)).all fun T =>
    (exceptionalSubsets (exceptionalAllowed e b T)).all fun E =>
      alternative T E || Nat.ble (exceptionalWidthTotal e b T E) (Nat.mul e exceptionalCapUnits)

/-- Check the physical width budget for every accepted support at this target residue. -/
def checkExceptionalDoubledTarget (e b : ℕ) : Bool :=
  checkExceptionalDoubledTargetWith e b (fun _ _ => false)

private theorem mem_exceptionalSubsets_of_sublist {xs ys : List ℕ} (h : xs <+ ys) :
    xs ∈ exceptionalSubsets ys := by
  induction h <;> simp_all [exceptionalSubsets]

/-- Extract either the checked budget or the specified alternative for an accepted support. -/
theorem exceptional_width_budget_or_alternative {e b : ℕ} {T E : List ℕ}
    {alternative : List ℕ → List ℕ → Bool}
    (hcheck : checkExceptionalDoubledTargetWith e b alternative = true) (hT : T <+ List.range e)
    (hvalid : exceptionalTailValid e b T = true) (hE : E <+ exceptionalAllowed e b T) :
    exceptionalWidthTotal e b T E ≤ e * exceptionalCapUnits ∨ alternative T E = true := by
  have hmem := List.mem_filter.mpr ⟨mem_exceptionalSubsets_of_sublist hT, hvalid⟩
  unfold checkExceptionalDoubledTargetWith at hcheck
  have htail := List.all_eq_true.mp hcheck T hmem
  have hslot := List.all_eq_true.mp htail E (mem_exceptionalSubsets_of_sublist hE)
  simp only [Bool.or_eq_true] at hslot
  rcases hslot with h | h
  · exact Or.inr h
  · exact Or.inl (Nat.ble_eq.mp h)

/-- Extract the checked budget for any accepted tail and prefix support. -/
theorem exceptional_width_budget_of_check {e b : ℕ} {T E : List ℕ}
    (hcheck : checkExceptionalDoubledTarget e b = true) (hT : T <+ List.range e)
    (hvalid : exceptionalTailValid e b T = true) (hE : E <+ exceptionalAllowed e b T) :
    exceptionalWidthTotal e b T E ≤ e * exceptionalCapUnits := by
  exact (exceptional_width_budget_or_alternative (alternative := fun _ _ => false) hcheck hT hvalid hE).resolve_right
    Bool.false_ne_true

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
/-- Both possible nonzero residues of a multiple of 420 modulo nine pass. -/
theorem checked_exceptional_nine :
    checkExceptionalDoubledTarget 9 3 = true ∧ checkExceptionalDoubledTarget 9 6 = true := by
  decide +kernel

end Erdos361.A15
