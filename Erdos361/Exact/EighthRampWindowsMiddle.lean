module

public import Erdos361.Exact.EighthRampWindowsLift
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch08
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch09
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch10
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch11
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch12
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch13
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch14
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch15
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch16
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch17

/-! # Strict moving-window comparisons on the order-eleven ramp -/

@[expose] public section

namespace Erdos361.Reciprocal.EighthRampWindows

set_option maxHeartbeats 8000000 in
private theorem windowBatch08 : StrictRange (11 / 1600) (3 / 400) := by
  strict_windows Erdos361.Row22.windowBatch08

set_option maxHeartbeats 8000000 in
private theorem windowBatch09 : StrictRange (3 / 400) (1 / 125) := by
  strict_windows Erdos361.Row22.windowBatch09

set_option maxHeartbeats 8000000 in
private theorem windowBatch10 : StrictRange (1 / 125) (71 / 8000) := by
  strict_windows Erdos361.Row22.windowBatch10

set_option maxHeartbeats 8000000 in
private theorem windowBatch11 : StrictRange (71 / 8000) (77 / 8000) := by
  strict_windows Erdos361.Row22.windowBatch11

set_option maxHeartbeats 8000000 in
private theorem windowBatch12 : StrictRange (77 / 8000) (21 / 2000) := by
  strict_windows Erdos361.Row22.windowBatch12

set_option maxHeartbeats 8000000 in
private theorem windowBatch13 : StrictRange (21 / 2000) (23 / 2000) := by
  strict_windows Erdos361.Row22.windowBatch13

set_option maxHeartbeats 8000000 in
private theorem windowBatch14 : StrictRange (23 / 2000) (1 / 80) := by
  strict_windows Erdos361.Row22.windowBatch14

set_option maxHeartbeats 8000000 in
private theorem windowBatch15 : StrictRange (1 / 80) (107 / 8000) := by
  strict_windows Erdos361.Row22.windowBatch15

set_option maxHeartbeats 8000000 in
private theorem windowBatch16 : StrictRange (107 / 8000) (9 / 640) := by
  strict_windows Erdos361.Row22.windowBatch16

set_option maxHeartbeats 8000000 in
private theorem windowBatch17 : StrictRange (9 / 640) (3 / 200) := by
  strict_windows Erdos361.Row22.windowBatch17

theorem cells8 : StrictRange (11 / 1600) (3 / 200) :=
  (join
    (join
      (join
        windowBatch08
        windowBatch09)
      (join
        windowBatch10
        (join
          windowBatch11
          windowBatch12)))
    (join
      (join
        windowBatch13
        windowBatch14)
      (join
        windowBatch15
        (join
          windowBatch16
          windowBatch17))))

end Erdos361.Reciprocal.EighthRampWindows
