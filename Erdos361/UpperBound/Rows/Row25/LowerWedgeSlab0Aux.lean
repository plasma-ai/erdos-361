module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSelected
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab0
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab0W32

/-! # Selected physical comparisons on lower-wedge cutoff slab 1 -/

@[expose] public section

namespace Erdos361.Row25

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def lowerWedgeSlab0AuxPart0 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((1, 0), .row (.nesting 0)),
  ((26, 0), .power 3 2 8),
  ((38, 1), .row (.lev 5)),
  ((57, 0), .row (.lev 4))]

private theorem lowerWedgeSlab0AuxPart0_checked :
    lowerWedgeSlab0AuxPart0.all (lowerWedgeSelectionAt lowerWedgeSlab0) = true := by
  decide +kernel

def lowerWedgeSlab0AuxPart1 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((57, 1), .row .five),
  ((57, 2), .row .seven),
  ((57, 4), .row (.lev 3)),
  ((58, 0), .row (.lev 4))]

private theorem lowerWedgeSlab0AuxPart1_checked :
    lowerWedgeSlab0AuxPart1.all (lowerWedgeSelectionAt lowerWedgeSlab0) = true := by
  decide +kernel

def lowerWedgeSlab0AuxPart2 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((58, 1), .row .five),
  ((58, 2), .row .seven),
  ((59, 0), .row (.lev 3)),
  ((59, 1), .row .five)]

private theorem lowerWedgeSlab0AuxPart2_checked :
    lowerWedgeSlab0AuxPart2.all (lowerWedgeSelectionAt lowerWedgeSlab0) = true := by
  decide +kernel

def lowerWedgeSlab0AuxPart3 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((59, 2), .row .seven),
  ((60, 0), .row (.lev 4)),
  ((60, 1), .row .five),
  ((60, 2), .row .seven)]

private theorem lowerWedgeSlab0AuxPart3_checked :
    lowerWedgeSlab0AuxPart3.all (lowerWedgeSelectionAt lowerWedgeSlab0) = true := by
  decide +kernel

def lowerWedgeSlab0AuxPart4 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((60, 4), .row (.lev 3)),
  ((64, 1), .row .five),
  ((64, 4), .row (.lev 4)),
  ((65, 1), .row .five)]

private theorem lowerWedgeSlab0AuxPart4_checked :
    lowerWedgeSlab0AuxPart4.all (lowerWedgeSelectionAt lowerWedgeSlab0) = true := by
  decide +kernel

def lowerWedgeSlab0AuxPart5 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((65, 2), .row .seven),
  ((65, 4), .row (.lev 3))]

private theorem lowerWedgeSlab0AuxPart5_checked :
    lowerWedgeSlab0AuxPart5.all (lowerWedgeSelectionAt lowerWedgeSlab0) = true := by
  decide +kernel

/-- Every non-W32 row of the slab, indexed in the common dual ledger. -/
def lowerWedgeSlab0Aux : List ((ℕ × ℕ) × LowerWedgeSelection) :=
  lowerWedgeSlab0AuxPart0 ++
  lowerWedgeSlab0AuxPart1 ++
  lowerWedgeSlab0AuxPart2 ++
  lowerWedgeSlab0AuxPart3 ++
  lowerWedgeSlab0AuxPart4 ++
  lowerWedgeSlab0AuxPart5

theorem lowerWedgeSlab0Aux_checked :
    lowerWedgeSlab0Aux.all (lowerWedgeSelectionAt lowerWedgeSlab0) = true := by
  simp only [lowerWedgeSlab0Aux, List.all_append,
    lowerWedgeSlab0AuxPart0_checked,
    lowerWedgeSlab0AuxPart1_checked,
    lowerWedgeSlab0AuxPart2_checked,
    lowerWedgeSlab0AuxPart3_checked,
    lowerWedgeSlab0AuxPart4_checked,
    lowerWedgeSlab0AuxPart5_checked, Bool.true_and]

theorem lowerWedgeSlab0Sources_checked :
    lowerWedgeSourcesOK lowerWedgeSlab0 lowerWedgeSlab0W32 lowerWedgeSlab0Aux = true := by
  decide +kernel

end Erdos361.Row25
