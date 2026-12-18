module

public import Erdos361.Certificates.Row16FloorSmall.Checker

/-! # Generated small-order target rows for the floor-rounded strip -/

@[expose] public section

namespace Erdos361.Certificates.Row16FloorSmall

/-- The two small orders and all target values allowed on multiples of sixty. -/
def targetRows : List (ℕ × ℕ × ℕ) := [(7, 1, 4), (7, 2, 4), (7, 3, 4), (7, 4, 4), (7, 5, 4), (7, 6, 4), (9, 3, 8), (9, 6, 8)]

/-- The closed support levels and their exact hit tests pass for all eight targets. -/
theorem floor_data_ok : targetRows.all (fun row => targetOK row.1 row.2.1 row.2.2) = true := by
  decide +kernel

end Erdos361.Certificates.Row16FloorSmall
