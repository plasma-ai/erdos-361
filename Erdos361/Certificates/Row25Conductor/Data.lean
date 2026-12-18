module

public import Erdos361.Certificates.Row25Conductor.Checker

/-! # Corners of the row 25 conductor comparisons (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row25Conductor

/-- The orders guarded in the shallow range of row 25: 8, 9 and 13 at heights through `1/4`,
and 19, 23 and 31 at heights through `1/5`. -/
theorem corners_ok :
    [8, 9, 13].all (fun e => cornersOK e ⟨41, 179⟩ ⟨47, 199⟩ ⟨1, 3⟩) = true ∧
      [19, 23, 31].all (fun e => cornersOK e ⟨41, 179⟩ ⟨47, 199⟩ ⟨1, 4⟩) = true := by
  decide +kernel

end Erdos361.Certificates.Row25Conductor
