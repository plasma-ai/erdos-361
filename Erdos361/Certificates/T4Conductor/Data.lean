module

public import Erdos361.Certificates.T4Conductor.Checker

/-! # Corners of the row 19 conductor comparisons (generated) -/

@[expose] public section

namespace Erdos361.Certificates.T4Conductor

/-- The orders guarded in the low-scale strips of row 19, at heights through `1/4`. -/
theorem corners_ok :
    [8, 9, 11, 13, 17, 19, 23, 29, 31, 43, 47].all (fun e => cornersOK e ⟨2, 8⟩ ⟨19, 79⟩ ⟨1, 3⟩) = true := by
  decide +kernel

end Erdos361.Certificates.T4Conductor
