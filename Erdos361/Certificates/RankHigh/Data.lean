module

public import Erdos361.Certificates.RankHigh.Checker

/-! # Generated endpoint checks for the T1 high-minimum cells -/

@[expose] public section

namespace Erdos361.Certificates.RankHigh

/-- Affine gates of the lower cutoff cell. -/
def lowerData : List Gate := [
  ⟨⟨2, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 14⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 14⟩, ⟨7, 59⟩, ⟨0, 0⟩⟩,
  ⟨⟨3, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 4⟩⟩,
  ⟨⟨0, 0⟩, ⟨9, 4⟩, ⟨17, 19⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 4⟩, ⟨3, 4⟩, ⟨0, 0⟩⟩]

/-- Every gate of the lower cell passes both endpoint checks. -/
theorem lowerData_ok : lowerData.all (Gate.check ⟨9, 21⟩ ⟨7, 15⟩) = true := by
  decide +kernel

/-- Affine gates of the upper cutoff cell. -/
def upperData : List Gate := [
  ⟨⟨2, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 14⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 4⟩, ⟨3, 19⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 4⟩, ⟨3, 4⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨9, 4⟩, ⟨17, 19⟩, ⟨0, 0⟩⟩,
  ⟨⟨3, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 4⟩⟩,
  ⟨⟨4, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 9⟩⟩,
  ⟨⟨4, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 19⟩⟩,
  ⟨⟨0, 0⟩, ⟨7, 4⟩, ⟨4, 4⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨24, 4⟩, ⟨13, 4⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨33, 4⟩, ⟨16, 4⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨8, 4⟩, ⟨13, 14⟩, ⟨0, 0⟩⟩]

/-- Every gate of the upper cell passes both endpoint checks. -/
theorem upperData_ok : upperData.all (Gate.check ⟨7, 15⟩ ⟨17, 35⟩) = true := by
  decide +kernel

end Erdos361.Certificates.RankHigh
