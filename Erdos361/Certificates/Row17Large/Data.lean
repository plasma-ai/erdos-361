module

public import Erdos361.Certificates.RankHigh.Checker
public import Mathlib.Data.Fin.VecNotation

/-! # Generated large-minimum gates for Row 17 -/

@[expose] public section

namespace Erdos361.Certificates.Row17Large

/-- The nine affine comparisons for the large-minimum interval. -/
def data : Fin 9 → RankHigh.Gate := ![
  ⟨⟨3, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 83⟩⟩,
  ⟨⟨2, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 55⟩⟩,
  ⟨⟨0, 0⟩, ⟨10, 6⟩, ⟨4, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨18, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 13⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 6⟩, ⟨3, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨12, 6⟩, ⟨11, 13⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨15, 13⟩, ⟨3, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨25, 6⟩, ⟨10, 6⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨5, 20⟩, ⟨2, 20⟩, ⟨0, 0⟩⟩]

/-- Every comparison passes at both cutoff endpoints. -/
theorem data_ok :
    (List.ofFn data).all (RankHigh.Gate.check ⟨13, 35⟩ ⟨2, 4⟩) = true := by
  decide +kernel

end Erdos361.Certificates.Row17Large
