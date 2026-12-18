module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSelected
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab2
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab2W32

/-! # Selected physical comparisons on lower-wedge cutoff slab 3 -/

@[expose] public section

namespace Erdos361.Row25

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def lowerWedgeSlab2AuxPart0 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((5, 5), .row (.nesting 0)),
  ((6, 2), .power 1 2 5),
  ((8, 2), .power 1 2 5),
  ((9, 3), .row (.lev 8))]

private theorem lowerWedgeSlab2AuxPart0_checked :
    lowerWedgeSlab2AuxPart0.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  decide +kernel

def lowerWedgeSlab2AuxPart1 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((10, 2), .row (.width 8)),
  ((11, 0), .row .top),
  ((11, 3), .row (.lev 8)),
  ((12, 0), .row .top)]

private theorem lowerWedgeSlab2AuxPart1_checked :
    lowerWedgeSlab2AuxPart1.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  decide +kernel

def lowerWedgeSlab2AuxPart2 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((13, 2), .power 1 2 5),
  ((14, 0), .row .top),
  ((14, 3), .row (.lev 8)),
  ((15, 0), .row .top)]

private theorem lowerWedgeSlab2AuxPart2_checked :
    lowerWedgeSlab2AuxPart2.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  decide +kernel

def lowerWedgeSlab2AuxPart3 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((16, 0), .row .top),
  ((17, 0), .row .top),
  ((17, 8), .row (.width 8)),
  ((18, 0), .row .top)]

private theorem lowerWedgeSlab2AuxPart3_checked :
    lowerWedgeSlab2AuxPart3.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  decide +kernel

def lowerWedgeSlab2AuxPart4 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((19, 0), .row .top),
  ((20, 0), .row .top),
  ((20, 8), .row (.width 8)),
  ((21, 0), .row .top)]

private theorem lowerWedgeSlab2AuxPart4_checked :
    lowerWedgeSlab2AuxPart4.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  decide +kernel

def lowerWedgeSlab2AuxPart5 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((22, 0), .row .top),
  ((22, 8), .row (.width 8)),
  ((24, 0), .row .top),
  ((25, 0), .row .top)]

private theorem lowerWedgeSlab2AuxPart5_checked :
    lowerWedgeSlab2AuxPart5.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  decide +kernel

def lowerWedgeSlab2AuxPart6 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((57, 3), .row (.lev 5)),
  ((58, 2), .power 5 1 22),
  ((59, 1), .power 2 1 6),
  ((59, 2), .row (.lev 5))]

private theorem lowerWedgeSlab2AuxPart6_checked :
    lowerWedgeSlab2AuxPart6.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  decide +kernel

def lowerWedgeSlab2AuxPart7 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((79, 2), .row .seven),
  ((79, 4), .row (.lev 4)),
  ((81, 0), .row (.lev 4)),
  ((81, 1), .row .five)]

private theorem lowerWedgeSlab2AuxPart7_checked :
    lowerWedgeSlab2AuxPart7.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  decide +kernel

def lowerWedgeSlab2AuxPart8 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((81, 2), .row .seven),
  ((82, 0), .row (.lev 4)),
  ((82, 1), .row .five),
  ((82, 2), .row .seven)]

private theorem lowerWedgeSlab2AuxPart8_checked :
    lowerWedgeSlab2AuxPart8.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  decide +kernel

def lowerWedgeSlab2AuxPart9 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((82, 4), .row (.lev 3)),
  ((83, 0), .row (.lev 3)),
  ((83, 1), .row .five),
  ((83, 2), .row .seven)]

private theorem lowerWedgeSlab2AuxPart9_checked :
    lowerWedgeSlab2AuxPart9.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  decide +kernel

def lowerWedgeSlab2AuxPart10 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((83, 4), .row (.lev 4)),
  ((84, 0), .row (.lev 3)),
  ((84, 1), .row .five),
  ((84, 2), .row .seven)]

private theorem lowerWedgeSlab2AuxPart10_checked :
    lowerWedgeSlab2AuxPart10.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  decide +kernel

def lowerWedgeSlab2AuxPart11 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((84, 4), .row (.lev 4)),
  ((87, 1), .row .five),
  ((87, 2), .row (.lev 3))]

private theorem lowerWedgeSlab2AuxPart11_checked :
    lowerWedgeSlab2AuxPart11.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  decide +kernel

/-- Every non-W32 row of the slab, indexed in the common dual ledger. -/
def lowerWedgeSlab2Aux : List ((ℕ × ℕ) × LowerWedgeSelection) :=
  lowerWedgeSlab2AuxPart0 ++
  lowerWedgeSlab2AuxPart1 ++
  lowerWedgeSlab2AuxPart2 ++
  lowerWedgeSlab2AuxPart3 ++
  lowerWedgeSlab2AuxPart4 ++
  lowerWedgeSlab2AuxPart5 ++
  lowerWedgeSlab2AuxPart6 ++
  lowerWedgeSlab2AuxPart7 ++
  lowerWedgeSlab2AuxPart8 ++
  lowerWedgeSlab2AuxPart9 ++
  lowerWedgeSlab2AuxPart10 ++
  lowerWedgeSlab2AuxPart11

theorem lowerWedgeSlab2Aux_checked :
    lowerWedgeSlab2Aux.all (lowerWedgeSelectionAt lowerWedgeSlab2) = true := by
  simp only [lowerWedgeSlab2Aux, List.all_append,
    lowerWedgeSlab2AuxPart0_checked,
    lowerWedgeSlab2AuxPart1_checked,
    lowerWedgeSlab2AuxPart2_checked,
    lowerWedgeSlab2AuxPart3_checked,
    lowerWedgeSlab2AuxPart4_checked,
    lowerWedgeSlab2AuxPart5_checked,
    lowerWedgeSlab2AuxPart6_checked,
    lowerWedgeSlab2AuxPart7_checked,
    lowerWedgeSlab2AuxPart8_checked,
    lowerWedgeSlab2AuxPart9_checked,
    lowerWedgeSlab2AuxPart10_checked,
    lowerWedgeSlab2AuxPart11_checked, Bool.true_and]

theorem lowerWedgeSlab2Sources_checked :
    lowerWedgeSourcesOK lowerWedgeSlab2 lowerWedgeSlab2W32 lowerWedgeSlab2Aux = true := by
  decide +kernel

end Erdos361.Row25
