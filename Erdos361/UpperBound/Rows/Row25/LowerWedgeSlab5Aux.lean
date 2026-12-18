module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSelected
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab5
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab5W32

/-! # Selected physical comparisons on lower-wedge cutoff slab 6 -/

@[expose] public section

namespace Erdos361.Row25

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def lowerWedgeSlab5AuxPart0 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((6, 2), .power 1 2 5),
  ((6, 3), .row (.lev 8)),
  ((6, 5), .row .top),
  ((9, 2), .power 1 2 5)]

private theorem lowerWedgeSlab5AuxPart0_checked :
    lowerWedgeSlab5AuxPart0.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart1 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((9, 5), .row .top),
  ((10, 0), .row .top),
  ((11, 0), .row .top),
  ((12, 1), .power 1 2 5)]

private theorem lowerWedgeSlab5AuxPart1_checked :
    lowerWedgeSlab5AuxPart1.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart2 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((12, 3), .row .top),
  ((13, 0), .row .top),
  ((14, 0), .row .top),
  ((15, 0), .row .top)]

private theorem lowerWedgeSlab5AuxPart2_checked :
    lowerWedgeSlab5AuxPart2.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart3 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((22, 4), .row (.nesting 0)),
  ((23, 4), .row (.nesting 0)),
  ((31, 1), .power 4 1 9),
  ((31, 3), .power 3 1 7)]

private theorem lowerWedgeSlab5AuxPart3_checked :
    lowerWedgeSlab5AuxPart3.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart4 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((31, 6), .row (.lev 6)),
  ((36, 3), .power 3 2 8),
  ((45, 5), .row (.lev 5)),
  ((46, 0), .power 2 1 6)]

private theorem lowerWedgeSlab5AuxPart4_checked :
    lowerWedgeSlab5AuxPart4.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart5 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((46, 3), .row (.lev 5)),
  ((47, 5), .row (.lev 5)),
  ((48, 5), .row (.lev 5)),
  ((49, 0), .power 2 1 6)]

private theorem lowerWedgeSlab5AuxPart5_checked :
    lowerWedgeSlab5AuxPart5.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart6 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((49, 3), .row (.lev 5)),
  ((57, 2), .power 2 1 6),
  ((58, 1), .power 1 1 5),
  ((58, 2), .power 2 1 6)]

private theorem lowerWedgeSlab5AuxPart6_checked :
    lowerWedgeSlab5AuxPart6.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart7 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((59, 1), .power 1 1 5),
  ((59, 2), .power 2 1 6),
  ((65, 0), .row (.lev 4)),
  ((65, 2), .power 2 1 7)]

private theorem lowerWedgeSlab5AuxPart7_checked :
    lowerWedgeSlab5AuxPart7.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart8 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((67, 0), .row (.lev 4)),
  ((67, 2), .power 2 1 7),
  ((68, 2), .power 2 1 7),
  ((68, 4), .row (.lev 4))]

private theorem lowerWedgeSlab5AuxPart8_checked :
    lowerWedgeSlab5AuxPart8.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart9 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((69, 2), .power 2 1 7),
  ((69, 4), .row (.lev 4)),
  ((70, 2), .row .seven),
  ((70, 4), .row (.lev 4))]

private theorem lowerWedgeSlab5AuxPart9_checked :
    lowerWedgeSlab5AuxPart9.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart10 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((71, 2), .row .seven),
  ((71, 4), .row (.lev 4)),
  ((72, 1), .row (.lev 3)),
  ((72, 2), .row .seven)]

private theorem lowerWedgeSlab5AuxPart10_checked :
    lowerWedgeSlab5AuxPart10.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart11 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((73, 0), .row (.lev 3)),
  ((73, 1), .row .five),
  ((73, 2), .row .seven),
  ((74, 1), .row (.lev 3))]

private theorem lowerWedgeSlab5AuxPart11_checked :
    lowerWedgeSlab5AuxPart11.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart12 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((74, 2), .row .seven),
  ((75, 0), .row (.lev 3)),
  ((75, 1), .row .five),
  ((75, 2), .row .seven)]

private theorem lowerWedgeSlab5AuxPart12_checked :
    lowerWedgeSlab5AuxPart12.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

def lowerWedgeSlab5AuxPart13 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((76, 0), .row (.lev 3)),
  ((76, 1), .row .five),
  ((76, 2), .row .seven)]

private theorem lowerWedgeSlab5AuxPart13_checked :
    lowerWedgeSlab5AuxPart13.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  decide +kernel

/-- Every non-W32 row of the slab, indexed in the common dual ledger. -/
def lowerWedgeSlab5Aux : List ((ℕ × ℕ) × LowerWedgeSelection) :=
  lowerWedgeSlab5AuxPart0 ++
  lowerWedgeSlab5AuxPart1 ++
  lowerWedgeSlab5AuxPart2 ++
  lowerWedgeSlab5AuxPart3 ++
  lowerWedgeSlab5AuxPart4 ++
  lowerWedgeSlab5AuxPart5 ++
  lowerWedgeSlab5AuxPart6 ++
  lowerWedgeSlab5AuxPart7 ++
  lowerWedgeSlab5AuxPart8 ++
  lowerWedgeSlab5AuxPart9 ++
  lowerWedgeSlab5AuxPart10 ++
  lowerWedgeSlab5AuxPart11 ++
  lowerWedgeSlab5AuxPart12 ++
  lowerWedgeSlab5AuxPart13

theorem lowerWedgeSlab5Aux_checked :
    lowerWedgeSlab5Aux.all (lowerWedgeSelectionAt lowerWedgeSlab5) = true := by
  simp only [lowerWedgeSlab5Aux, List.all_append,
    lowerWedgeSlab5AuxPart0_checked,
    lowerWedgeSlab5AuxPart1_checked,
    lowerWedgeSlab5AuxPart2_checked,
    lowerWedgeSlab5AuxPart3_checked,
    lowerWedgeSlab5AuxPart4_checked,
    lowerWedgeSlab5AuxPart5_checked,
    lowerWedgeSlab5AuxPart6_checked,
    lowerWedgeSlab5AuxPart7_checked,
    lowerWedgeSlab5AuxPart8_checked,
    lowerWedgeSlab5AuxPart9_checked,
    lowerWedgeSlab5AuxPart10_checked,
    lowerWedgeSlab5AuxPart11_checked,
    lowerWedgeSlab5AuxPart12_checked,
    lowerWedgeSlab5AuxPart13_checked, Bool.true_and]

theorem lowerWedgeSlab5Sources_checked :
    lowerWedgeSourcesOK lowerWedgeSlab5 lowerWedgeSlab5W32 lowerWedgeSlab5Aux = true := by
  decide +kernel

end Erdos361.Row25
