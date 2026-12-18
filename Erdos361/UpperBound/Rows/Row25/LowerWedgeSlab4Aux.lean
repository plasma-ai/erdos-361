module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSelected
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab4
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab4W32

/-! # Selected physical comparisons on lower-wedge cutoff slab 5 -/

@[expose] public section

namespace Erdos361.Row25

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def lowerWedgeSlab4AuxPart0 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((3, 6), .row .top),
  ((4, 2), .power 1 2 5),
  ((5, 2), .power 1 2 5),
  ((7, 2), .power 1 2 5)]

private theorem lowerWedgeSlab4AuxPart0_checked :
    lowerWedgeSlab4AuxPart0.all (lowerWedgeSelectionAt lowerWedgeSlab4) = true := by
  decide +kernel

def lowerWedgeSlab4AuxPart1 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((10, 2), .power 1 2 5),
  ((13, 0), .row .top),
  ((14, 0), .row .top),
  ((15, 0), .row .top)]

private theorem lowerWedgeSlab4AuxPart1_checked :
    lowerWedgeSlab4AuxPart1.all (lowerWedgeSelectionAt lowerWedgeSlab4) = true := by
  decide +kernel

def lowerWedgeSlab4AuxPart2 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((16, 0), .row .top),
  ((17, 0), .row .top),
  ((18, 0), .row .top),
  ((27, 4), .row (.nesting 0))]

private theorem lowerWedgeSlab4AuxPart2_checked :
    lowerWedgeSlab4AuxPart2.all (lowerWedgeSelectionAt lowerWedgeSlab4) = true := by
  decide +kernel

def lowerWedgeSlab4AuxPart3 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((28, 4), .row (.nesting 0)),
  ((50, 3), .row (.lev 5)),
  ((51, 0), .power 2 1 6),
  ((51, 3), .row (.lev 5))]

private theorem lowerWedgeSlab4AuxPart3_checked :
    lowerWedgeSlab4AuxPart3.all (lowerWedgeSelectionAt lowerWedgeSlab4) = true := by
  decide +kernel

def lowerWedgeSlab4AuxPart4 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((53, 1), .power 2 1 6),
  ((53, 3), .row (.lev 5)),
  ((61, 2), .power 2 1 6),
  ((65, 1), .power 3 1 9)]

private theorem lowerWedgeSlab4AuxPart4_checked :
    lowerWedgeSlab4AuxPart4.all (lowerWedgeSelectionAt lowerWedgeSlab4) = true := by
  decide +kernel

def lowerWedgeSlab4AuxPart5 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((72, 2), .row .seven),
  ((72, 4), .row (.lev 4)),
  ((73, 2), .row .seven),
  ((73, 4), .row (.lev 4))]

private theorem lowerWedgeSlab4AuxPart5_checked :
    lowerWedgeSlab4AuxPart5.all (lowerWedgeSelectionAt lowerWedgeSlab4) = true := by
  decide +kernel

def lowerWedgeSlab4AuxPart6 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((74, 1), .row (.lev 3)),
  ((74, 2), .row .seven),
  ((74, 4), .row (.lev 4)),
  ((75, 0), .row (.lev 3))]

private theorem lowerWedgeSlab4AuxPart6_checked :
    lowerWedgeSlab4AuxPart6.all (lowerWedgeSelectionAt lowerWedgeSlab4) = true := by
  decide +kernel

def lowerWedgeSlab4AuxPart7 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((75, 1), .row .five),
  ((75, 2), .row .seven),
  ((75, 4), .row (.lev 4)),
  ((76, 0), .row (.lev 3))]

private theorem lowerWedgeSlab4AuxPart7_checked :
    lowerWedgeSlab4AuxPart7.all (lowerWedgeSelectionAt lowerWedgeSlab4) = true := by
  decide +kernel

def lowerWedgeSlab4AuxPart8 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((76, 1), .row .five),
  ((76, 2), .row .seven),
  ((77, 0), .row (.lev 3)),
  ((77, 1), .row .five)]

private theorem lowerWedgeSlab4AuxPart8_checked :
    lowerWedgeSlab4AuxPart8.all (lowerWedgeSelectionAt lowerWedgeSlab4) = true := by
  decide +kernel

def lowerWedgeSlab4AuxPart9 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((77, 2), .row .seven)]

private theorem lowerWedgeSlab4AuxPart9_checked :
    lowerWedgeSlab4AuxPart9.all (lowerWedgeSelectionAt lowerWedgeSlab4) = true := by
  decide +kernel

/-- Every non-W32 row of the slab, indexed in the common dual ledger. -/
def lowerWedgeSlab4Aux : List ((ℕ × ℕ) × LowerWedgeSelection) :=
  lowerWedgeSlab4AuxPart0 ++
  lowerWedgeSlab4AuxPart1 ++
  lowerWedgeSlab4AuxPart2 ++
  lowerWedgeSlab4AuxPart3 ++
  lowerWedgeSlab4AuxPart4 ++
  lowerWedgeSlab4AuxPart5 ++
  lowerWedgeSlab4AuxPart6 ++
  lowerWedgeSlab4AuxPart7 ++
  lowerWedgeSlab4AuxPart8 ++
  lowerWedgeSlab4AuxPart9

theorem lowerWedgeSlab4Aux_checked :
    lowerWedgeSlab4Aux.all (lowerWedgeSelectionAt lowerWedgeSlab4) = true := by
  simp only [lowerWedgeSlab4Aux, List.all_append,
    lowerWedgeSlab4AuxPart0_checked,
    lowerWedgeSlab4AuxPart1_checked,
    lowerWedgeSlab4AuxPart2_checked,
    lowerWedgeSlab4AuxPart3_checked,
    lowerWedgeSlab4AuxPart4_checked,
    lowerWedgeSlab4AuxPart5_checked,
    lowerWedgeSlab4AuxPart6_checked,
    lowerWedgeSlab4AuxPart7_checked,
    lowerWedgeSlab4AuxPart8_checked,
    lowerWedgeSlab4AuxPart9_checked, Bool.true_and]

theorem lowerWedgeSlab4Sources_checked :
    lowerWedgeSourcesOK lowerWedgeSlab4 lowerWedgeSlab4W32 lowerWedgeSlab4Aux = true := by
  decide +kernel

end Erdos361.Row25
