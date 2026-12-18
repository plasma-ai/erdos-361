module

public import Erdos361.UpperBound.Rows.Row22.Assembly
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch00
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch01
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch02
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch03
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch04
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch05
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch06
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch07
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch08
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch09
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch10
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch11
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch12
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch13
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch14
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch15
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch16
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch17
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch18
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch19
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch20
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch21
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch22
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch23
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch24
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch25
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch26
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch27
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch28
import Erdos361.UpperBound.Rows.Row22.WindowCells.Batch29

/-! # The closed moving window range of Row 22 -/

@[expose] public section

namespace Erdos361.Row22

/-- The window comparisons cover the closed small-scale range off eleven. -/
theorem windows : Range (1 / 285) (1 / 24) :=
  (Range.join
    (Range.join
      (Range.join
        (Range.join
          windowBatch00
          (Range.join
            windowBatch01
            windowBatch02))
        (Range.join
          (Range.join
            windowBatch03
            windowBatch04)
          (Range.join
            windowBatch05
            windowBatch06)))
      (Range.join
        (Range.join
          (Range.join
            windowBatch07
            windowBatch08)
          (Range.join
            windowBatch09
            windowBatch10))
        (Range.join
          (Range.join
            windowBatch11
            windowBatch12)
          (Range.join
            windowBatch13
            windowBatch14))))
    (Range.join
      (Range.join
        (Range.join
          windowBatch15
          (Range.join
            windowBatch16
            windowBatch17))
        (Range.join
          (Range.join
            windowBatch18
            windowBatch19)
          (Range.join
            windowBatch20
            windowBatch21)))
      (Range.join
        (Range.join
          (Range.join
            windowBatch22
            windowBatch23)
          (Range.join
            windowBatch24
            windowBatch25))
        (Range.join
          (Range.join
            windowBatch26
            windowBatch27)
          (Range.join
            windowBatch28
            windowBatch29)))))

end Erdos361.Row22
