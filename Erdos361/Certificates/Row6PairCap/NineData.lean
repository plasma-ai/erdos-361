module

public import Erdos361.Certificates.Row6PairCap.Checker

/-! # Row 6 order-nine duals (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

/-- An exact sparse dual for every eligible subset of one half support. -/
def nineBlock0 : List NineBranch := [
  ([0, 1, 4, 5], [], [(.cap 0, ⟨1, 0⟩)]),
  ([0, 1, 4, 5], [1], [(.cap 0, ⟨2, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩)]),
  ([0, 1, 4, 5], [4], [(.cap 0, ⟨2, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 1, 4, 5], [5], [(.cap 0, ⟨5, 5⟩),
    (.deficit [5, 5, 5, 5, 5, 5], ⟨1, 5⟩)]),
  ([0, 1, 4, 5], [6], [(.cap 0, ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩)]),
  ([0, 1, 4, 5], [1, 4], [(.cap 0, ⟨1, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 1, 4, 5], [1, 5], [(.cap 0, ⟨1, 1⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [5, 5, 5, 5, 5, 5], ⟨1, 5⟩)]),
  ([0, 1, 4, 5], [1, 6], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩)]),
  ([0, 1, 4, 5], [4, 5], [(.cap 0, ⟨1, 1⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩),
    (.deficit [5, 5, 5, 5, 5, 5], ⟨1, 5⟩)]),
  ([0, 1, 4, 5], [4, 6], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 1, 4, 5], [5, 6], [(.cap 0, ⟨1, 2⟩),
    (.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [5, 5, 5, 6], ⟨1, 2⟩)]),
  ([0, 1, 4, 5], [1, 4, 5], [(.cap 0, ⟨1, 5⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩),
    (.deficit [1, 1, 5, 5], ⟨1, 1⟩)]),
  ([0, 1, 4, 5], [1, 4, 6], [(.tail [6, 6], ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 1, 4, 5], [1, 5, 6], [(.deficit [1, 5, 6], ⟨1, 0⟩)]),
  ([0, 1, 4, 5], [4, 5, 6], [(.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩),
    (.deficit [5, 5, 5, 6], ⟨1, 2⟩)]),
  ([0, 1, 4, 5], [1, 4, 5, 6], [(.tail [4, 4], ⟨1, 1⟩),
    (.deficit [1, 5, 6], ⟨1, 0⟩)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every branch of this block passes the order-nine bound. -/
theorem nineBlock0_ok : nineBlock0.all (fun (T, Q, rows) => nineOK T Q rows) = true := by
  decide +kernel

/-- An exact sparse dual for every eligible subset of one half support. -/
def nineBlock1 : List NineBranch := [
  ([0, 1, 4, 7], [], [(.cap 0, ⟨1, 0⟩)]),
  ([0, 1, 4, 7], [1], [(.cap 0, ⟨2, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [4], [(.cap 0, ⟨2, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [6], [(.cap 0, ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩)]),
  ([0, 1, 4, 7], [7], [(.cap 0, ⟨2, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [1, 4], [(.cap 0, ⟨1, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [1, 6], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [1, 7], [(.cap 0, ⟨1, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [4, 6], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [4, 7], [(.cap 0, ⟨1, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [6, 7], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [1, 4, 6], [(.tail [6, 6], ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [1, 4, 7], [(.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [1, 6, 7], [(.tail [6, 6], ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [4, 6, 7], [(.tail [6, 6], ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 1, 4, 7], [1, 4, 6, 7], [(.tail [6, 6], ⟨1, 1⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every branch of this block passes the order-nine bound. -/
theorem nineBlock1_ok : nineBlock1.all (fun (T, Q, rows) => nineOK T Q rows) = true := by
  decide +kernel

/-- An exact sparse dual for every eligible subset of one half support. -/
def nineBlock2 : List NineBranch := [
  ([0, 1, 5, 8], [], [(.cap 0, ⟨1, 0⟩)]),
  ([0, 1, 5, 8], [1], [(.cap 0, ⟨2, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩)]),
  ([0, 1, 5, 8], [5], [(.cap 0, ⟨5, 5⟩),
    (.deficit [5, 5, 5, 5, 5, 5], ⟨1, 5⟩)]),
  ([0, 1, 5, 8], [6], [(.cap 0, ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩)]),
  ([0, 1, 5, 8], [8], [(.cap 0, ⟨1, 0⟩),
    (.tail [8, 8], ⟨1, 1⟩)]),
  ([0, 1, 5, 8], [1, 5], [(.cap 0, ⟨1, 1⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [5, 5, 5, 5, 5, 5], ⟨1, 5⟩)]),
  ([0, 1, 5, 8], [1, 6], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩)]),
  ([0, 1, 5, 8], [1, 8], [(.cap 0, ⟨2, 2⟩),
    (.tail [8, 8], ⟨1, 1⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩)]),
  ([0, 1, 5, 8], [5, 6], [(.cap 0, ⟨1, 2⟩),
    (.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [5, 5, 5, 6], ⟨1, 2⟩)]),
  ([0, 1, 5, 8], [5, 8], [(.cap 0, ⟨5, 11⟩),
    (.deficit [5, 8, 8], ⟨1, 1⟩),
    (.deficit [5, 5, 5, 5, 5, 5], ⟨1, 11⟩)]),
  ([0, 1, 5, 8], [6, 8], [(.cap 0, ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.tail [8, 8], ⟨1, 1⟩)]),
  ([0, 1, 5, 8], [1, 5, 6], [(.deficit [1, 5, 6], ⟨1, 0⟩)]),
  ([0, 1, 5, 8], [1, 5, 8], [(.cap 0, ⟨1, 11⟩),
    (.deficit [1, 1, 1], ⟨1, 5⟩),
    (.deficit [5, 8, 8], ⟨1, 1⟩),
    (.deficit [1, 1, 5, 5], ⟨1, 3⟩)]),
  ([0, 1, 5, 8], [1, 6, 8], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.tail [8, 8], ⟨1, 1⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩)]),
  ([0, 1, 5, 8], [5, 6, 8], [(.tail [5, 8], ⟨1, 6⟩),
    (.deficit [6, 6], ⟨3, 6⟩),
    (.deficit [5, 8, 8], ⟨3, 6⟩),
    (.deficit [5, 5, 5, 6], ⟨1, 6⟩)]),
  ([0, 1, 5, 8], [1, 5, 6, 8], [(.tail [5, 8], ⟨5, 6⟩),
    (.deficit [6, 6], ⟨3, 6⟩),
    (.deficit [1, 1, 1], ⟨2, 6⟩),
    (.deficit [1, 5, 6], ⟨1, 6⟩),
    (.deficit [5, 8, 8], ⟨1, 6⟩)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every branch of this block passes the order-nine bound. -/
theorem nineBlock2_ok : nineBlock2.all (fun (T, Q, rows) => nineOK T Q rows) = true := by
  decide +kernel

/-- An exact sparse dual for every eligible subset of one half support. -/
def nineBlock3 : List NineBranch := [
  ([0, 1, 7, 8], [], [(.cap 0, ⟨1, 0⟩)]),
  ([0, 1, 7, 8], [1], [(.cap 0, ⟨2, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩)]),
  ([0, 1, 7, 8], [6], [(.cap 0, ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩)]),
  ([0, 1, 7, 8], [7], [(.cap 0, ⟨2, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 1, 7, 8], [8], [(.cap 0, ⟨5, 5⟩),
    (.deficit [8, 8, 8, 8, 8, 8], ⟨1, 5⟩)]),
  ([0, 1, 7, 8], [1, 6], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩)]),
  ([0, 1, 7, 8], [1, 7], [(.cap 0, ⟨1, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 1, 7, 8], [1, 8], [(.cap 0, ⟨1, 1⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [8, 8, 8, 8, 8, 8], ⟨1, 5⟩)]),
  ([0, 1, 7, 8], [6, 7], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 1, 7, 8], [6, 8], [(.cap 0, ⟨1, 2⟩),
    (.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [6, 8, 8, 8], ⟨1, 2⟩)]),
  ([0, 1, 7, 8], [7, 8], [(.cap 0, ⟨1, 1⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩),
    (.deficit [8, 8, 8, 8, 8, 8], ⟨1, 5⟩)]),
  ([0, 1, 7, 8], [1, 6, 7], [(.tail [6, 6], ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 1, 7, 8], [1, 6, 8], [(.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [6, 8, 8, 8], ⟨1, 2⟩)]),
  ([0, 1, 7, 8], [1, 7, 8], [(.cap 0, ⟨1, 5⟩),
    (.deficit [1, 1, 1], ⟨1, 2⟩),
    (.deficit [7, 7, 8, 8], ⟨1, 1⟩)]),
  ([0, 1, 7, 8], [6, 7, 8], [(.deficit [6, 7, 8], ⟨1, 0⟩)]),
  ([0, 1, 7, 8], [1, 6, 7, 8], [(.tail [1, 1], ⟨1, 1⟩),
    (.deficit [6, 7, 8], ⟨1, 0⟩)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every branch of this block passes the order-nine bound. -/
theorem nineBlock3_ok : nineBlock3.all (fun (T, Q, rows) => nineOK T Q rows) = true := by
  decide +kernel

/-- An exact sparse dual for every eligible subset of one half support. -/
def nineBlock4 : List NineBranch := [
  ([0, 2, 4, 5], [], [(.cap 0, ⟨1, 0⟩)]),
  ([0, 2, 4, 5], [2], [(.cap 0, ⟨5, 5⟩),
    (.deficit [2, 2, 2, 2, 2, 2], ⟨1, 5⟩)]),
  ([0, 2, 4, 5], [4], [(.cap 0, ⟨2, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 2, 4, 5], [5], [(.cap 0, ⟨1, 0⟩),
    (.tail [5, 5], ⟨1, 1⟩)]),
  ([0, 2, 4, 5], [6], [(.cap 0, ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩)]),
  ([0, 2, 4, 5], [2, 4], [(.cap 0, ⟨1, 1⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩),
    (.deficit [2, 2, 2, 2, 2, 2], ⟨1, 5⟩)]),
  ([0, 2, 4, 5], [2, 5], [(.cap 0, ⟨5, 11⟩),
    (.deficit [2, 5, 5], ⟨1, 1⟩),
    (.deficit [2, 2, 2, 2, 2, 2], ⟨1, 11⟩)]),
  ([0, 2, 4, 5], [2, 6], [(.cap 0, ⟨1, 2⟩),
    (.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [2, 2, 2, 6], ⟨1, 2⟩)]),
  ([0, 2, 4, 5], [4, 5], [(.cap 0, ⟨2, 2⟩),
    (.tail [5, 5], ⟨1, 1⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 2, 4, 5], [4, 6], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 2, 4, 5], [5, 6], [(.cap 0, ⟨1, 1⟩),
    (.tail [5, 5], ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩)]),
  ([0, 2, 4, 5], [2, 4, 5], [(.cap 0, ⟨1, 11⟩),
    (.deficit [2, 5, 5], ⟨1, 1⟩),
    (.deficit [4, 4, 4], ⟨1, 5⟩),
    (.deficit [2, 2, 4, 4], ⟨1, 3⟩)]),
  ([0, 2, 4, 5], [2, 4, 6], [(.deficit [2, 4, 6], ⟨1, 0⟩)]),
  ([0, 2, 4, 5], [2, 5, 6], [(.tail [2, 5], ⟨1, 6⟩),
    (.deficit [6, 6], ⟨3, 6⟩),
    (.deficit [2, 5, 5], ⟨3, 6⟩),
    (.deficit [2, 2, 2, 6], ⟨1, 6⟩)]),
  ([0, 2, 4, 5], [4, 5, 6], [(.cap 0, ⟨1, 5⟩),
    (.tail [5, 5], ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 2, 4, 5], [2, 4, 5, 6], [(.tail [2, 5], ⟨5, 6⟩),
    (.deficit [6, 6], ⟨3, 6⟩),
    (.deficit [2, 4, 6], ⟨1, 6⟩),
    (.deficit [2, 5, 5], ⟨1, 6⟩),
    (.deficit [4, 4, 4], ⟨2, 6⟩)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every branch of this block passes the order-nine bound. -/
theorem nineBlock4_ok : nineBlock4.all (fun (T, Q, rows) => nineOK T Q rows) = true := by
  decide +kernel

/-- An exact sparse dual for every eligible subset of one half support. -/
def nineBlock5 : List NineBranch := [
  ([0, 2, 4, 7], [], [(.cap 0, ⟨1, 0⟩)]),
  ([0, 2, 4, 7], [2], [(.cap 0, ⟨5, 5⟩),
    (.deficit [2, 2, 2, 2, 2, 2], ⟨1, 5⟩)]),
  ([0, 2, 4, 7], [4], [(.cap 0, ⟨2, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 2, 4, 7], [6], [(.cap 0, ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩)]),
  ([0, 2, 4, 7], [7], [(.cap 0, ⟨2, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 2, 4, 7], [2, 4], [(.cap 0, ⟨1, 1⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩),
    (.deficit [2, 2, 2, 2, 2, 2], ⟨1, 5⟩)]),
  ([0, 2, 4, 7], [2, 6], [(.cap 0, ⟨1, 2⟩),
    (.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [2, 2, 2, 6], ⟨1, 2⟩)]),
  ([0, 2, 4, 7], [2, 7], [(.cap 0, ⟨1, 1⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩),
    (.deficit [2, 2, 2, 2, 2, 2], ⟨1, 5⟩)]),
  ([0, 2, 4, 7], [4, 6], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩)]),
  ([0, 2, 4, 7], [4, 7], [(.cap 0, ⟨1, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 2, 4, 7], [6, 7], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 2, 4, 7], [2, 4, 6], [(.deficit [2, 4, 6], ⟨1, 0⟩)]),
  ([0, 2, 4, 7], [2, 4, 7], [(.cap 0, ⟨1, 5⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩),
    (.deficit [2, 2, 4, 4], ⟨1, 1⟩)]),
  ([0, 2, 4, 7], [2, 6, 7], [(.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩),
    (.deficit [2, 2, 2, 6], ⟨1, 2⟩)]),
  ([0, 2, 4, 7], [4, 6, 7], [(.tail [6, 6], ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [4, 4, 4], ⟨1, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 2, 4, 7], [2, 4, 6, 7], [(.tail [7, 7], ⟨1, 1⟩),
    (.deficit [2, 4, 6], ⟨1, 0⟩)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every branch of this block passes the order-nine bound. -/
theorem nineBlock5_ok : nineBlock5.all (fun (T, Q, rows) => nineOK T Q rows) = true := by
  decide +kernel

/-- An exact sparse dual for every eligible subset of one half support. -/
def nineBlock6 : List NineBranch := [
  ([0, 2, 5, 8], [], [(.cap 0, ⟨1, 0⟩)]),
  ([0, 2, 5, 8], [2], [(.cap 0, ⟨1, 0⟩),
    (.tail [2, 2], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [5], [(.cap 0, ⟨1, 0⟩),
    (.tail [5, 5], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [6], [(.cap 0, ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [8], [(.cap 0, ⟨1, 0⟩),
    (.tail [8, 8], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [2, 5], [(.cap 0, ⟨1, 1⟩),
    (.tail [2, 2], ⟨1, 3⟩),
    (.deficit [2, 5, 5], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [2, 6], [(.cap 0, ⟨1, 1⟩),
    (.tail [2, 2], ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [2, 8], [(.cap 0, ⟨1, 1⟩),
    (.tail [8, 8], ⟨1, 3⟩),
    (.deficit [2, 2, 8], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [5, 6], [(.cap 0, ⟨1, 1⟩),
    (.tail [5, 5], ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [5, 8], [(.cap 0, ⟨1, 1⟩),
    (.tail [5, 5], ⟨1, 3⟩),
    (.deficit [5, 8, 8], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [6, 8], [(.cap 0, ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.tail [8, 8], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [2, 5, 6], [(.tail [2, 2], ⟨1, 3⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [2, 5, 5], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [2, 5, 8], [(.deficit [2, 2, 8], ⟨1, 2⟩),
    (.deficit [2, 5, 5], ⟨1, 2⟩),
    (.deficit [5, 8, 8], ⟨1, 2⟩)]),
  ([0, 2, 5, 8], [2, 6, 8], [(.deficit [6, 6], ⟨1, 1⟩),
    (.tail [8, 8], ⟨1, 3⟩),
    (.deficit [2, 2, 8], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [5, 6, 8], [(.tail [5, 5], ⟨1, 3⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [5, 8, 8], ⟨1, 1⟩)]),
  ([0, 2, 5, 8], [2, 5, 6, 8], [(.tail [6, 6], ⟨1, 1⟩),
    (.deficit [2, 2, 8], ⟨1, 2⟩),
    (.deficit [2, 5, 5], ⟨1, 2⟩),
    (.deficit [5, 8, 8], ⟨1, 2⟩)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every branch of this block passes the order-nine bound. -/
theorem nineBlock6_ok : nineBlock6.all (fun (T, Q, rows) => nineOK T Q rows) = true := by
  decide +kernel

/-- An exact sparse dual for every eligible subset of one half support. -/
def nineBlock7 : List NineBranch := [
  ([0, 2, 7, 8], [], [(.cap 0, ⟨1, 0⟩)]),
  ([0, 2, 7, 8], [2], [(.cap 0, ⟨1, 0⟩),
    (.tail [2, 2], ⟨1, 1⟩)]),
  ([0, 2, 7, 8], [6], [(.cap 0, ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩)]),
  ([0, 2, 7, 8], [7], [(.cap 0, ⟨2, 2⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 2, 7, 8], [8], [(.cap 0, ⟨5, 5⟩),
    (.deficit [8, 8, 8, 8, 8, 8], ⟨1, 5⟩)]),
  ([0, 2, 7, 8], [2, 6], [(.cap 0, ⟨1, 1⟩),
    (.tail [2, 2], ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩)]),
  ([0, 2, 7, 8], [2, 7], [(.cap 0, ⟨2, 2⟩),
    (.tail [2, 2], ⟨1, 1⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 2, 7, 8], [2, 8], [(.cap 0, ⟨5, 11⟩),
    (.deficit [2, 2, 8], ⟨1, 1⟩),
    (.deficit [8, 8, 8, 8, 8, 8], ⟨1, 11⟩)]),
  ([0, 2, 7, 8], [6, 7], [(.cap 0, ⟨1, 5⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 2, 7, 8], [6, 8], [(.cap 0, ⟨1, 2⟩),
    (.deficit [6, 6], ⟨1, 2⟩),
    (.deficit [6, 8, 8, 8], ⟨1, 2⟩)]),
  ([0, 2, 7, 8], [7, 8], [(.cap 0, ⟨1, 1⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩),
    (.deficit [8, 8, 8, 8, 8, 8], ⟨1, 5⟩)]),
  ([0, 2, 7, 8], [2, 6, 7], [(.cap 0, ⟨1, 5⟩),
    (.tail [2, 2], ⟨1, 1⟩),
    (.deficit [6, 6], ⟨1, 1⟩),
    (.deficit [7, 7, 7], ⟨1, 2⟩)]),
  ([0, 2, 7, 8], [2, 6, 8], [(.tail [2, 8], ⟨1, 6⟩),
    (.deficit [6, 6], ⟨3, 6⟩),
    (.deficit [2, 2, 8], ⟨3, 6⟩),
    (.deficit [6, 8, 8, 8], ⟨1, 6⟩)]),
  ([0, 2, 7, 8], [2, 7, 8], [(.cap 0, ⟨1, 11⟩),
    (.deficit [2, 2, 8], ⟨1, 1⟩),
    (.deficit [7, 7, 7], ⟨1, 5⟩),
    (.deficit [7, 7, 8, 8], ⟨1, 3⟩)]),
  ([0, 2, 7, 8], [6, 7, 8], [(.deficit [6, 7, 8], ⟨1, 0⟩)]),
  ([0, 2, 7, 8], [2, 6, 7, 8], [(.tail [2, 8], ⟨5, 6⟩),
    (.deficit [6, 6], ⟨3, 6⟩),
    (.deficit [2, 2, 8], ⟨1, 6⟩),
    (.deficit [6, 7, 8], ⟨1, 6⟩),
    (.deficit [7, 7, 7], ⟨2, 6⟩)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every branch of this block passes the order-nine bound. -/
theorem nineBlock7_ok : nineBlock7.all (fun (T, Q, rows) => nineOK T Q rows) = true := by
  decide +kernel

/-- All half-support blocks at order nine. -/
def nineTable : List NineBranch :=
  nineBlock0 ++
  nineBlock1 ++
  nineBlock2 ++
  nineBlock3 ++
  nineBlock4 ++
  nineBlock5 ++
  nineBlock6 ++
  nineBlock7

/-- All order-nine branches pass the bound. -/
theorem nineTable_ok : nineTable.all (fun (T, Q, rows) => nineOK T Q rows) = true := by
  simp [nineTable, List.all_append, nineBlock0_ok,
    nineBlock1_ok,
    nineBlock2_ok,
    nineBlock3_ok,
    nineBlock4_ok,
    nineBlock5_ok,
    nineBlock6_ok,
    nineBlock7_ok]

end Erdos361.Certificates.Row6PairCap
