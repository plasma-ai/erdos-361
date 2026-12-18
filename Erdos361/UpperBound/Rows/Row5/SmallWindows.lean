module

public import Erdos361.UpperBound.Rows.Row5.SmallWindowRows
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch00
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch01
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch02
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch03
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch04
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch05
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch06
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch07
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch08
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch09
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch10
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch11
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch12
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch13
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch14
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch15
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch16
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch17
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch18
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch19
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch20
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch21
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch22
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch23
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch24
import Erdos361.UpperBound.Rows.Row5.SmallWindowCells.Batch25

/-! # The closed small-scale window range of Row 5 -/

@[expose] public section

namespace Erdos361.Row5

/-- The window comparisons prove the small-scale bound. -/
theorem smallBound : SmallBound :=
  (SmallWindowRange.join
    (SmallWindowRange.join
      (SmallWindowRange.join
        (SmallWindowRange.join
          smallWindowBatch00
          (SmallWindowRange.join
            smallWindowBatch01
            smallWindowBatch02))
        (SmallWindowRange.join
          smallWindowBatch03
          (SmallWindowRange.join
            smallWindowBatch04
            smallWindowBatch05)))
      (SmallWindowRange.join
        (SmallWindowRange.join
          smallWindowBatch06
          (SmallWindowRange.join
            smallWindowBatch07
            smallWindowBatch08))
        (SmallWindowRange.join
          (SmallWindowRange.join
            smallWindowBatch09
            smallWindowBatch10)
          (SmallWindowRange.join
            smallWindowBatch11
            smallWindowBatch12))))
    (SmallWindowRange.join
      (SmallWindowRange.join
        (SmallWindowRange.join
          smallWindowBatch13
          (SmallWindowRange.join
            smallWindowBatch14
            smallWindowBatch15))
        (SmallWindowRange.join
          smallWindowBatch16
          (SmallWindowRange.join
            smallWindowBatch17
            smallWindowBatch18)))
      (SmallWindowRange.join
        (SmallWindowRange.join
          smallWindowBatch19
          (SmallWindowRange.join
            smallWindowBatch20
            smallWindowBatch21))
        (SmallWindowRange.join
          (SmallWindowRange.join
            smallWindowBatch22
            smallWindowBatch23)
          (SmallWindowRange.join
            smallWindowBatch24
            smallWindowBatch25)))))

/-- The signed-phase bounds suffice for the fixed-cutoff row. -/
theorem holds_of_middle_bounds (hmid : MiddleBounds) :
    (⟨4620, 59 / 140, 59 / 140, 0, 1 / 10⟩ : MiddleRow).Holds :=
  holds_of_window_bounds hmid smallBound

end Erdos361.Row5
