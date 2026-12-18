module

public import Erdos361.Exact.EighthRampWindowsLift
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch00
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch01
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch02
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch03
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch04
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch05
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch06
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch07

/-! # Strict moving-window comparisons on the order-eleven ramp -/

@[expose] public section

namespace Erdos361.Reciprocal.EighthRampWindows

set_option maxHeartbeats 8000000 in
private theorem windowBatch00 : StrictRange (1 / 285) (857 / 228000) := by
  strict_windows Erdos361.Row22.windowBatch00

set_option maxHeartbeats 8000000 in
private theorem windowBatch01 : StrictRange (857 / 228000) (3713 / 912000) := by
  strict_windows Erdos361.Row22.windowBatch01

set_option maxHeartbeats 8000000 in
private theorem windowBatch02 : StrictRange (3713 / 912000) (3941 / 912000) := by
  strict_windows Erdos361.Row22.windowBatch02

set_option maxHeartbeats 8000000 in
private theorem windowBatch03 : StrictRange (3941 / 912000) (11 / 2375) := by
  strict_windows Erdos361.Row22.windowBatch03

set_option maxHeartbeats 8000000 in
private theorem windowBatch04 : StrictRange (11 / 2375) (1 / 200) := by
  strict_windows Erdos361.Row22.windowBatch04

set_option maxHeartbeats 8000000 in
private theorem windowBatch05 : StrictRange (1 / 200) (9 / 1600) := by
  strict_windows Erdos361.Row22.windowBatch05

set_option maxHeartbeats 8000000 in
private theorem windowBatch06 : StrictRange (9 / 1600) (1 / 160) := by
  strict_windows Erdos361.Row22.windowBatch06

set_option maxHeartbeats 8000000 in
private theorem windowBatch07 : StrictRange (1 / 160) (11 / 1600) := by
  strict_windows Erdos361.Row22.windowBatch07

theorem cells0 : StrictRange (1 / 285) (11 / 1600) :=
  (join
    (join
      (join
        windowBatch00
        windowBatch01)
      (join
        windowBatch02
        windowBatch03))
    (join
      (join
        windowBatch04
        windowBatch05)
      (join
        windowBatch06
        windowBatch07)))

end Erdos361.Reciprocal.EighthRampWindows
