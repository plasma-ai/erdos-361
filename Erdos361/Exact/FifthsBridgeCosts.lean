module

public import Erdos361.Certificates.Row5Mid.bandA
public import Erdos361.Certificates.Row5Mid.bandBD2
public import Erdos361.Certificates.Row5Mid.bandBT2
public import Erdos361.Certificates.Row5Mid.low1
public import Erdos361.Certificates.Row5Mid.low2
public import Erdos361.Certificates.Row5Mid.low3

/-!
# Strict signed-phase certificates at 59/140

Each hole consists of a single piece. In the reflected family the prefix
uses three or four windows, so both shell gates have nonzero slopes. The rows and
phase strips keep their original benchmark while the final costs are
checked against a smaller one.
-/

@[expose] public section

namespace Erdos361.Certificates.Row6Mid.Fifths

open Row5Mid

open Cert8A (Piece)
open T7Phase (Group)

def strictSource (p : Piece) : Bool :=
  match p.src with
  | .fam2 .. => true
  | .fam3t K .. => Nat.beq K 4 || Nat.beq K 3
  | .fam3s K .. => Nat.beq K 4

def strictHoles (holes : List (List Piece)) : Bool :=
  holes.all fun ps => Nat.beq ps.length 1 && ps.all strictSource

def strictBench : NQ := ⟨999999999, 9999999999⟩

def strictCost (gc : Group × Cell) : Bool :=
  strictHoles gc.1.holes && gc.2.boundsOKAt strictBench gc.1 gc.1.frames gc.1.subcells

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_low1_strict : tiling_low1.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_low2_strict : tiling_low2.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_low3_strict : tiling_low3.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_bandA_strict : tiling_bandA.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_bandBT2_strict : tiling_bandBT2.all strictCost = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tiling_bandBD2_strict : tiling_bandBD2.all strictCost = true := by
  decide +kernel

end Erdos361.Certificates.Row6Mid.Fifths
