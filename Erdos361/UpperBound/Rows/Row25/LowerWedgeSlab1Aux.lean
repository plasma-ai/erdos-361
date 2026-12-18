module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSelected
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab1
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab1W32

/-! # Selected physical comparisons on lower-wedge cutoff slab 2 -/

@[expose] public section

namespace Erdos361.Row25

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def lowerWedgeSlab1AuxPart0 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((3, 0), .row (.nesting 0)),
  ((3, 1), .row (.lev 8)),
  ((37, 1), .power 2 1 6),
  ((37, 2), .row (.lev 5))]

private theorem lowerWedgeSlab1AuxPart0_checked :
    lowerWedgeSlab1AuxPart0.all (lowerWedgeSelectionAt lowerWedgeSlab1) = true := by
  decide +kernel

def lowerWedgeSlab1AuxPart1 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((38, 1), .power 2 1 6),
  ((38, 2), .row (.lev 5)),
  ((57, 0), .row (.lev 4)),
  ((57, 1), .row .five)]

private theorem lowerWedgeSlab1AuxPart1_checked :
    lowerWedgeSlab1AuxPart1.all (lowerWedgeSelectionAt lowerWedgeSlab1) = true := by
  decide +kernel

def lowerWedgeSlab1AuxPart2 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((57, 2), .row .seven),
  ((57, 4), .power 3 1 9),
  ((59, 0), .row (.lev 4)),
  ((59, 1), .row .five)]

private theorem lowerWedgeSlab1AuxPart2_checked :
    lowerWedgeSlab1AuxPart2.all (lowerWedgeSelectionAt lowerWedgeSlab1) = true := by
  decide +kernel

def lowerWedgeSlab1AuxPart3 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((59, 2), .row .seven),
  ((59, 4), .row (.lev 3)),
  ((60, 0), .row (.lev 4)),
  ((60, 1), .row .five)]

private theorem lowerWedgeSlab1AuxPart3_checked :
    lowerWedgeSlab1AuxPart3.all (lowerWedgeSelectionAt lowerWedgeSlab1) = true := by
  decide +kernel

def lowerWedgeSlab1AuxPart4 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((60, 2), .row .seven),
  ((60, 4), .row (.lev 3)),
  ((61, 0), .row (.lev 3)),
  ((61, 1), .row .five)]

private theorem lowerWedgeSlab1AuxPart4_checked :
    lowerWedgeSlab1AuxPart4.all (lowerWedgeSelectionAt lowerWedgeSlab1) = true := by
  decide +kernel

def lowerWedgeSlab1AuxPart5 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((61, 2), .row .seven),
  ((61, 4), .row (.lev 4)),
  ((65, 1), .row .five),
  ((65, 2), .row (.lev 3))]

private theorem lowerWedgeSlab1AuxPart5_checked :
    lowerWedgeSlab1AuxPart5.all (lowerWedgeSelectionAt lowerWedgeSlab1) = true := by
  decide +kernel

/-- Every non-W32 row of the slab, indexed in the common dual ledger. -/
def lowerWedgeSlab1Aux : List ((ℕ × ℕ) × LowerWedgeSelection) :=
  lowerWedgeSlab1AuxPart0 ++
  lowerWedgeSlab1AuxPart1 ++
  lowerWedgeSlab1AuxPart2 ++
  lowerWedgeSlab1AuxPart3 ++
  lowerWedgeSlab1AuxPart4 ++
  lowerWedgeSlab1AuxPart5

theorem lowerWedgeSlab1Aux_checked :
    lowerWedgeSlab1Aux.all (lowerWedgeSelectionAt lowerWedgeSlab1) = true := by
  simp only [lowerWedgeSlab1Aux, List.all_append,
    lowerWedgeSlab1AuxPart0_checked,
    lowerWedgeSlab1AuxPart1_checked,
    lowerWedgeSlab1AuxPart2_checked,
    lowerWedgeSlab1AuxPart3_checked,
    lowerWedgeSlab1AuxPart4_checked,
    lowerWedgeSlab1AuxPart5_checked, Bool.true_and]

theorem lowerWedgeSlab1Sources_checked :
    lowerWedgeSourcesOK lowerWedgeSlab1 lowerWedgeSlab1W32 lowerWedgeSlab1Aux = true := by
  decide +kernel

end Erdos361.Row25
