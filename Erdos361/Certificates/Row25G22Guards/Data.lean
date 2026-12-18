module

public import Erdos361.Certificates.Row25G22Guards.Checker

/-! # Corners of the row 25 conductor guards with improved zero width (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row25G22Guards

/-- The orders guarded in row 25, with the zero width `D/2 - 1/200`: 8, 9, 13
and 17 at heights through `1/4`, 19 and 23 through `73/300`, 29 and 31 through `7/30`, and 43
and 47 through `11/50`. -/
theorem corners_ok :
    [8, 9, 13, 17].all (fun e => cornersOK e ⟨1, 199⟩ ⟨41, 179⟩ ⟨47, 199⟩ ⟨1, 3⟩) = true ∧
      [19, 23].all (fun e => cornersOK e ⟨1, 199⟩ ⟨41, 179⟩ ⟨47, 199⟩ ⟨73, 299⟩) = true ∧
      [29, 31].all (fun e => cornersOK e ⟨1, 199⟩ ⟨41, 179⟩ ⟨47, 199⟩ ⟨7, 29⟩) = true ∧
      [43, 47].all (fun e => cornersOK e ⟨1, 199⟩ ⟨41, 179⟩ ⟨47, 199⟩ ⟨11, 49⟩) = true := by
  decide +kernel

end Erdos361.Certificates.Row25G22Guards
