module

public import Erdos361.Certificates.Residues.Normalization

/-! # Checked relabeling data for short-prefix targets -/

@[expose] public section

namespace Erdos361.Certificates.Residues

/-- Witnesses covering all short-prefix target residues. -/
def shortTargetRelabelings : List TargetRelabeling := [
  ⟨1, 1, 1⟩,
  ⟨1, 2, 3⟩,
  ⟨1, 2, 4⟩,
  ⟨1, 2, 6⟩,
  ⟨1, 3, 2⟩,
  ⟨1, 3, 4⟩,
  ⟨1, 3, 5⟩,
  ⟨1, 4, 2⟩,
  ⟨1, 4, 3⟩,
  ⟨1, 4, 4⟩,
  ⟨1, 5, 3⟩,
  ⟨1, 5, 9⟩,
  ⟨1, 6, 2⟩,
  ⟨1, 6, 6⟩,
  ⟨1, 7, 8⟩,
  ⟨1, 8, 7⟩,
  ⟨1, 9, 5⟩,
  ⟨1, 10, 10⟩,
  ⟨2, 1, 1⟩,
  ⟨2, 3, 3⟩,
  ⟨2, 3, 7⟩,
  ⟨2, 7, 3⟩,
  ⟨2, 9, 9⟩,
  ⟨3, 1, 1⟩,
  ⟨3, 2, 5⟩,
  ⟨4, 1, 1⟩
]

/-- The relabeling table handles every admissible order and target. -/
theorem shortTargetRelabelings_ok : relabelingsOK shortTargetRelabelings = true := by
  decide +kernel

end Erdos361.Certificates.Residues
