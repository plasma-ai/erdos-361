module

public import Erdos361.UpperBound.Anchors.A15.DoubledExceptionalPruned

/-! # Order-nineteen support batches -/

@[expose] public section

namespace Erdos361.A15

/-- The eight choices besides the pair containing zero and the fixed point. -/
def nineteenReflectedPairs : List (ℕ × ℕ) :=
  [(2, 18), (3, 17), (4, 16), (5, 15), (6, 14), (7, 13), (8, 12), (9, 11)]

/-- Select one representative from each reflected pair. -/
def nineteenTailChoices : List (ℕ × ℕ) → List (List ℕ)
  | [] => [[]]
  | (x, y) :: rest =>
    let choices := nineteenTailChoices rest
    choices.map (x :: ·) ++ choices.map (y :: ·)

/-- The saturated normalized tail supports at order nineteen. -/
def nineteenDoubledTails : List (List ℕ) :=
  (nineteenTailChoices nineteenReflectedPairs).map (0 :: ·)

/-- Check every occupied support under one saturated order-nineteen tail. -/
def checkNineteenDoubledTail (T : List ℕ) : Bool :=
  checkExceptionalContinuations 19 1 T (fun _ _ => false) [] (exceptionalAllowed 19 1 T)

/-- Verify a batch of at most 64 order-nineteen tails. -/
def checkNineteenDoubledBatch (offset : ℕ) : Bool :=
  ((nineteenDoubledTails.drop offset).take 64).all checkNineteenDoubledTail

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
/-- The normalized order-nineteen tail census has 256 supports. -/
theorem nineteenDoubledTails_length : nineteenDoubledTails.length = 256 := by
  decide +kernel

/-- A checked batch and a checked suffix give the check at the batch's starting offset. -/
theorem checked_nineteen_suffix {offset : ℕ} (hbatch : checkNineteenDoubledBatch offset = true)
    (hsuffix : (nineteenDoubledTails.drop (offset + 64)).all checkNineteenDoubledTail = true) :
    (nineteenDoubledTails.drop offset).all checkNineteenDoubledTail = true := by
  rw [← List.take_append_drop 64 (nineteenDoubledTails.drop offset), List.all_append, List.drop_drop,
    Bool.and_eq_true]
  exact ⟨hbatch, hsuffix⟩

end Erdos361.A15
