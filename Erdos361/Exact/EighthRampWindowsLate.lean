module

public import Erdos361.Exact.EighthRampWindowsLift
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch18
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch19
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch20
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch21
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch22
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch23
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch24
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch25
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch26
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch27
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch28
import all Erdos361.UpperBound.Rows.Row22.WindowCells.Batch29

/-! # Strict moving-window comparisons on the order-eleven ramp -/

@[expose] public section

namespace Erdos361.Reciprocal.EighthRampWindows

set_option maxHeartbeats 8000000 in
private theorem windowBatch18 : StrictRange (3 / 200) (7 / 400) := by
  strict_windows Erdos361.Row22.windowBatch18

set_option maxHeartbeats 8000000 in
private theorem windowBatch19 : StrictRange (7 / 400) (1 / 50) := by
  strict_windows Erdos361.Row22.windowBatch19

set_option maxHeartbeats 8000000 in
private theorem windowBatch20 : StrictRange (1 / 50) (9 / 400) := by
  strict_windows Erdos361.Row22.windowBatch20

set_option maxHeartbeats 8000000 in
private theorem windowBatch21 : StrictRange (9 / 400) (3 / 125) := by
  strict_windows Erdos361.Row22.windowBatch21

set_option maxHeartbeats 8000000 in
private theorem windowBatch22 : StrictRange (3 / 125) (1 / 40) := by
  strict_windows Erdos361.Row22.windowBatch22

set_option maxHeartbeats 8000000 in
private theorem windowBatch23 : StrictRange (1 / 40) (11 / 400) := by
  strict_windows Erdos361.Row22.windowBatch23

set_option maxHeartbeats 8000000 in
private theorem windowBatch24 : StrictRange (11 / 400) (3 / 100) := by
  strict_windows Erdos361.Row22.windowBatch24

set_option maxHeartbeats 8000000 in
private theorem windowBatch25 : StrictRange (3 / 100) (129 / 4000) := by
  strict_windows Erdos361.Row22.windowBatch25

set_option maxHeartbeats 8000000 in
private theorem windowBatch26 : StrictRange (129 / 4000) (139 / 4000) := by
  strict_windows Erdos361.Row22.windowBatch26

set_option maxHeartbeats 8000000 in
private theorem windowBatch27 : StrictRange (139 / 4000) (149 / 4000) := by
  strict_windows Erdos361.Row22.windowBatch27

set_option maxHeartbeats 8000000 in
private theorem windowBatch28 : StrictRange (149 / 4000) (159 / 4000) := by
  strict_windows Erdos361.Row22.windowBatch28

set_option maxHeartbeats 8000000 in
private theorem windowBatch29 : StrictRange (159 / 4000) (1 / 24) := by
  strict_windows Erdos361.Row22.windowBatch29

theorem cells18 : StrictRange (3 / 200) (1 / 24) :=
  (join
    (join
      (join
        windowBatch18
        (join
          windowBatch19
          windowBatch20))
      (join
        windowBatch21
        (join
          windowBatch22
          windowBatch23)))
    (join
      (join
        windowBatch24
        (join
          windowBatch25
          windowBatch26))
      (join
        windowBatch27
        (join
          windowBatch28
          windowBatch29))))

end Erdos361.Reciprocal.EighthRampWindows
