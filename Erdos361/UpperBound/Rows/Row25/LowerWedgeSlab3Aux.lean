module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSelected
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3W32

/-! # Selected physical comparisons on lower-wedge cutoff slab 4 -/

@[expose] public section

namespace Erdos361.Row25

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def lowerWedgeSlab3AuxPart0 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((5, 0), .row .top),
  ((6, 0), .row .top),
  ((7, 0), .row .top),
  ((7, 8), .row (.width 8))]

private theorem lowerWedgeSlab3AuxPart0_checked :
    lowerWedgeSlab3AuxPart0.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart1 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((8, 0), .row .top),
  ((9, 0), .row .top),
  ((9, 8), .row (.width 8)),
  ((10, 2), .power 1 2 5)]

private theorem lowerWedgeSlab3AuxPart1_checked :
    lowerWedgeSlab3AuxPart1.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart2 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((12, 0), .row .top),
  ((12, 3), .row (.width 8)),
  ((14, 0), .row .top),
  ((14, 3), .row (.width 8))]

private theorem lowerWedgeSlab3AuxPart2_checked :
    lowerWedgeSlab3AuxPart2.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart3 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((15, 0), .row .top),
  ((15, 8), .row (.width 8)),
  ((17, 0), .row .top),
  ((17, 3), .row (.width 8))]

private theorem lowerWedgeSlab3AuxPart3_checked :
    lowerWedgeSlab3AuxPart3.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart4 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((19, 0), .row .top),
  ((19, 3), .row (.width 8)),
  ((20, 0), .row .top),
  ((20, 8), .row (.width 8))]

private theorem lowerWedgeSlab3AuxPart4_checked :
    lowerWedgeSlab3AuxPart4.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart5 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((21, 6), .row .top),
  ((24, 0), .row .top),
  ((24, 3), .row (.width 8)),
  ((26, 0), .row .top)]

private theorem lowerWedgeSlab3AuxPart5_checked :
    lowerWedgeSlab3AuxPart5.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart6 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((26, 3), .row (.width 8)),
  ((27, 0), .row .top),
  ((27, 8), .row (.width 8)),
  ((29, 0), .row .top)]

private theorem lowerWedgeSlab3AuxPart6_checked :
    lowerWedgeSlab3AuxPart6.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart7 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((29, 3), .row (.width 8)),
  ((31, 0), .row .top),
  ((31, 8), .row (.width 8)),
  ((35, 0), .row .top)]

private theorem lowerWedgeSlab3AuxPart7_checked :
    lowerWedgeSlab3AuxPart7.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart8 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((35, 8), .row (.width 8)),
  ((36, 2), .power 1 2 5),
  ((37, 0), .row .top),
  ((37, 8), .row (.width 8))]

private theorem lowerWedgeSlab3AuxPart8_checked :
    lowerWedgeSlab3AuxPart8.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart9 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((38, 6), .row .top),
  ((41, 0), .row .top),
  ((41, 8), .row (.width 8)),
  ((43, 0), .row .top)]

private theorem lowerWedgeSlab3AuxPart9_checked :
    lowerWedgeSlab3AuxPart9.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart10 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((43, 8), .row (.width 8)),
  ((46, 0), .row .top),
  ((46, 8), .row (.width 8)),
  ((48, 0), .row .top)]

private theorem lowerWedgeSlab3AuxPart10_checked :
    lowerWedgeSlab3AuxPart10.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart11 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((48, 8), .row (.width 8)),
  ((49, 6), .row .top),
  ((52, 0), .row .top),
  ((52, 8), .row (.width 8))]

private theorem lowerWedgeSlab3AuxPart11_checked :
    lowerWedgeSlab3AuxPart11.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart12 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((54, 0), .row .top),
  ((54, 8), .row (.width 8)),
  ((56, 2), .power 1 2 5),
  ((57, 2), .power 1 2 5)]

private theorem lowerWedgeSlab3AuxPart12_checked :
    lowerWedgeSlab3AuxPart12.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart13 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((58, 0), .row .top),
  ((59, 0), .row .top),
  ((60, 0), .row .top),
  ((61, 0), .row .top)]

private theorem lowerWedgeSlab3AuxPart13_checked :
    lowerWedgeSlab3AuxPart13.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart14 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((62, 0), .row .top),
  ((71, 4), .row (.nesting 0)),
  ((79, 3), .power 3 1 7),
  ((79, 5), .row (.lev 6))]

private theorem lowerWedgeSlab3AuxPart14_checked :
    lowerWedgeSlab3AuxPart14.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart15 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((95, 1), .power 2 1 6),
  ((95, 2), .row (.lev 5)),
  ((96, 2), .row (.lev 5)),
  ((97, 2), .power 2 1 6)]

private theorem lowerWedgeSlab3AuxPart15_checked :
    lowerWedgeSlab3AuxPart15.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart16 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((97, 3), .row (.lev 5)),
  ((98, 1), .power 2 1 6),
  ((98, 2), .row (.lev 5)),
  ((100, 2), .row (.lev 5))]

private theorem lowerWedgeSlab3AuxPart16_checked :
    lowerWedgeSlab3AuxPart16.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart17 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((119, 2), .row .seven),
  ((119, 4), .row (.lev 4)),
  ((120, 0), .row .seven),
  ((120, 2), .row (.lev 4))]

private theorem lowerWedgeSlab3AuxPart17_checked :
    lowerWedgeSlab3AuxPart17.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart18 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((121, 0), .row (.lev 4)),
  ((121, 1), .row .five),
  ((121, 2), .row .seven),
  ((121, 4), .row (.lev 3))]

private theorem lowerWedgeSlab3AuxPart18_checked :
    lowerWedgeSlab3AuxPart18.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart19 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((122, 0), .row (.lev 3)),
  ((122, 1), .row .five),
  ((122, 2), .row .seven),
  ((122, 4), .row (.lev 4))]

private theorem lowerWedgeSlab3AuxPart19_checked :
    lowerWedgeSlab3AuxPart19.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart20 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((123, 0), .row (.lev 3)),
  ((123, 1), .row .five),
  ((123, 2), .row .seven),
  ((123, 4), .row (.lev 4))]

private theorem lowerWedgeSlab3AuxPart20_checked :
    lowerWedgeSlab3AuxPart20.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

def lowerWedgeSlab3AuxPart21 : List ((ℕ × ℕ) × LowerWedgeSelection) := [
  ((124, 0), .row (.lev 3)),
  ((124, 1), .row .five),
  ((124, 2), .row .seven)]

private theorem lowerWedgeSlab3AuxPart21_checked :
    lowerWedgeSlab3AuxPart21.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  decide +kernel

/-- Every non-W32 row of the slab, indexed in the common dual ledger. -/
def lowerWedgeSlab3Aux : List ((ℕ × ℕ) × LowerWedgeSelection) :=
  lowerWedgeSlab3AuxPart0 ++
  lowerWedgeSlab3AuxPart1 ++
  lowerWedgeSlab3AuxPart2 ++
  lowerWedgeSlab3AuxPart3 ++
  lowerWedgeSlab3AuxPart4 ++
  lowerWedgeSlab3AuxPart5 ++
  lowerWedgeSlab3AuxPart6 ++
  lowerWedgeSlab3AuxPart7 ++
  lowerWedgeSlab3AuxPart8 ++
  lowerWedgeSlab3AuxPart9 ++
  lowerWedgeSlab3AuxPart10 ++
  lowerWedgeSlab3AuxPart11 ++
  lowerWedgeSlab3AuxPart12 ++
  lowerWedgeSlab3AuxPart13 ++
  lowerWedgeSlab3AuxPart14 ++
  lowerWedgeSlab3AuxPart15 ++
  lowerWedgeSlab3AuxPart16 ++
  lowerWedgeSlab3AuxPart17 ++
  lowerWedgeSlab3AuxPart18 ++
  lowerWedgeSlab3AuxPart19 ++
  lowerWedgeSlab3AuxPart20 ++
  lowerWedgeSlab3AuxPart21

theorem lowerWedgeSlab3Aux_checked :
    lowerWedgeSlab3Aux.all (lowerWedgeSelectionAt lowerWedgeSlab3) = true := by
  simp only [lowerWedgeSlab3Aux, List.all_append,
    lowerWedgeSlab3AuxPart0_checked,
    lowerWedgeSlab3AuxPart1_checked,
    lowerWedgeSlab3AuxPart2_checked,
    lowerWedgeSlab3AuxPart3_checked,
    lowerWedgeSlab3AuxPart4_checked,
    lowerWedgeSlab3AuxPart5_checked,
    lowerWedgeSlab3AuxPart6_checked,
    lowerWedgeSlab3AuxPart7_checked,
    lowerWedgeSlab3AuxPart8_checked,
    lowerWedgeSlab3AuxPart9_checked,
    lowerWedgeSlab3AuxPart10_checked,
    lowerWedgeSlab3AuxPart11_checked,
    lowerWedgeSlab3AuxPart12_checked,
    lowerWedgeSlab3AuxPart13_checked,
    lowerWedgeSlab3AuxPart14_checked,
    lowerWedgeSlab3AuxPart15_checked,
    lowerWedgeSlab3AuxPart16_checked,
    lowerWedgeSlab3AuxPart17_checked,
    lowerWedgeSlab3AuxPart18_checked,
    lowerWedgeSlab3AuxPart19_checked,
    lowerWedgeSlab3AuxPart20_checked,
    lowerWedgeSlab3AuxPart21_checked, Bool.true_and]

theorem lowerWedgeSlab3Sources_checked :
    lowerWedgeSourcesOK lowerWedgeSlab3 lowerWedgeSlab3W32 lowerWedgeSlab3Aux = true := by
  decide +kernel

end Erdos361.Row25
