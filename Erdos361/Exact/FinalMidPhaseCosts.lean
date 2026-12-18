module

public import Erdos361.Certificates.Row6Mid.Tilings

/-!
# Strict signed-phase certificates at 37/84

Each hole consists of a single piece. In the reflected family the prefix
uses four windows, so both shell gates have nonzero slopes. The rows and
phase strips keep their original benchmark while the final costs are
checked against a smaller one.
-/

@[expose] public section

namespace Erdos361.Certificates.Row6Mid

open Cert8A (Piece)
open T7Phase (Group)

def strictSource (p : Piece) : Bool :=
  match p.src with
  | .fam2 .. => true
  | .fam3t K .. => Nat.beq K 4
  | .fam3s .. => false

def strictHoles (holes : List (List Piece)) : Bool :=
  holes.all fun ps => Nat.beq ps.length 1 && ps.all strictSource

def strictBench : NQ := ⟨2999999999, 27999999999⟩

def strictCost (gc : Group × Cell) : Bool :=
  strictHoles gc.1.holes && gc.2.boundsOKAt strictBench gc.1 gc.1.frames gc.1.subcells

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g1_strict : tiling_g1.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g2_strict : tiling_g2.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g3_strict : tiling_g3.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g3t4_strict : tiling_g3t4.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g3d4_strict : tiling_g3d4.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g4t4_strict : tiling_g4t4.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g4d4_strict : tiling_g4d4.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g5t3_strict : tiling_g5t3.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g5d3_strict : tiling_g5d3.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g6t3_strict : tiling_g6t3.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g6d3_strict : tiling_g6d3.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g6d4_strict : tiling_g6d4.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_g6dt34_strict : tiling_g6dt34.all strictCost = true := by
  decide +kernel

end Erdos361.Certificates.Row6Mid
