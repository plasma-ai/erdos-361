module

public import Erdos361.Certificates.Row17MediumUpper.Geometry

/-! # Generated affine duals for the upper-middle scale gates -/

@[expose] public section

namespace Erdos361.Certificates.Row17MediumUpper

private def trimmedWeights : List (List NQ) := [
  [NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 7 4, NQ.ofFrac 0 1],
  [NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 5 2, NQ.ofFrac 0 1, NQ.ofFrac 0 1],
  [NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1],
  [NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 7 4, NQ.ofFrac 0 1],
  [NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 2 3, NQ.ofFrac 0 1],
  [NQ.ofFrac 0 1, NQ.ofFrac 4 7, NQ.ofFrac 1 2, NQ.ofFrac 0 1, NQ.ofFrac 0 1]
]

private theorem trimmedChecked : checkCase trimmedRows trimmedGates trimmedWeights = true := by
  decide +kernel

/-- All trimmed gates hold whenever the region constraints hold. -/
theorem trimmedSound {s a : ℝ} (h : Holds trimmedRows s a) : Holds trimmedGates s a :=
  checkCase_sound trimmedChecked h

private def untrimmedWeights : List (List NQ) := [
  [NQ.ofFrac 1 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 3 1, NQ.ofFrac 0 1],
  [NQ.ofFrac 2 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 3 1],
  [NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 4 1],
  [NQ.ofFrac 0 1, NQ.ofFrac 3 1, NQ.ofFrac 2 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1],
  [NQ.ofFrac 0 1, NQ.ofFrac 8 15, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 7 15],
  [NQ.ofFrac 1 7, NQ.ofFrac 0 1, NQ.ofFrac 5 28, NQ.ofFrac 0 1, NQ.ofFrac 0 1]
]

private theorem untrimmedChecked : checkCase untrimmedRows untrimmedGates untrimmedWeights = true := by
  decide +kernel

/-- All untrimmed gates hold whenever the region constraints hold. -/
theorem untrimmedSound {s a : ℝ} (h : Holds untrimmedRows s a) : Holds untrimmedGates s a :=
  checkCase_sound untrimmedChecked h

private def shellWeights : List (List NQ) := [
  [NQ.ofFrac 0 1, NQ.ofFrac 6 7, NQ.ofFrac 0 1, NQ.ofFrac 5 28, NQ.ofFrac 0 1, NQ.ofFrac 0 1],
  [NQ.ofFrac 8 7, NQ.ofFrac 0 1, NQ.ofFrac 51 28, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1],
  [NQ.ofFrac 0 1, NQ.ofFrac 2 7, NQ.ofFrac 0 1, NQ.ofFrac 9 14, NQ.ofFrac 0 1, NQ.ofFrac 0 1],
  [NQ.ofFrac 0 1, NQ.ofFrac 32 49, NQ.ofFrac 55 196, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1]
]

private theorem shellChecked : checkCase shellRows shellGates shellWeights = true := by
  decide +kernel

/-- All shell gates hold whenever the region constraints hold. -/
theorem shellSound {s a : ℝ} (h : Holds shellRows s a) : Holds shellGates s a :=
  checkCase_sound shellChecked h

private def donorWeights : List (List NQ) := [
  [NQ.ofFrac 3 7, NQ.ofFrac 0 1, NQ.ofFrac 5 14, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1],
  [NQ.ofFrac 10 49, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 0 1, NQ.ofFrac 38 21]
]

private theorem donorChecked : checkCase donorRows donorGates donorWeights = true := by
  decide +kernel

/-- All donor gates hold whenever the region constraints hold. -/
theorem donorSound {s a : ℝ} (h : Holds donorRows s a) : Holds donorGates s a :=
  checkCase_sound donorChecked h

end Erdos361.Certificates.Row17MediumUpper
