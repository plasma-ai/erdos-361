module

public import Erdos361.Certificates.T5bSevenfold.Checker

/-! # The order-thirteen growth comparison at its exceptional rank

At rank two, the two-label support has unshortened tails through arity thirteen.
The two cutoff slabs use the upper endpoint for the available widths and the lower
endpoint for the benchmark. -/

@[expose] public section

namespace Erdos361.Certificates.T5bSevenfold

open A15Powers

/-- Growth widths on the cutoff slab `[7/23, 505/1656]`. -/
def g27GrowthLeft : Spec := ⟨4620, 3, 26, (NQ.ofFrac 597 10000), (NQ.ofFrac 631 10000),
  (NQ.ofFrac 505 1656), (NQ.ofFrac 260513 2070000), (NQ.ofFrac 33 598), []⟩

/-- The width witnesses for each normalized two-label support of `g27GrowthLeft`. -/
def g27GrowthLeftCases : List (ℕ × ℕ × List ℕ × List Choice) := [
  (13, 1, [0, 3], [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨2, 7, 9⟩, ⟨2, 2, 0⟩, ⟨3, 1, 0⟩, ⟨3, 3, 0⟩,
    ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨3, 2, 0⟩, ⟨2, 4, 4⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩]),
  (13, 1, [0, 4], [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 8, 10⟩, ⟨2, 2, 0⟩, ⟨2, 1, 0⟩,
    ⟨2, 2, 0⟩, ⟨2, 4, 5⟩, ⟨2, 3, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨2, 3, 0⟩]),
  (13, 1, [0, 5], [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩, ⟨2, 1, 0⟩, ⟨2, 6, 8⟩, ⟨3, 2, 0⟩,
    ⟨4, 1, 0⟩, ⟨2, 5, 5⟩, ⟨2, 1, 0⟩, ⟨2, 3, 4⟩, ⟨2, 2, 0⟩, ⟨3, 1, 0⟩]),
  (13, 1, [0, 6], [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩, ⟨2, 9, 11⟩,
    ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨5, 1, 0⟩, ⟨3, 2, 0⟩, ⟨3, 4, 0⟩]),
  (13, 1, [0, 12], [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨4, 1, 0⟩, ⟨5, 1, 0⟩,
    ⟨2, 2, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩, ⟨3, 3, 4⟩, ⟨2, 5, 6⟩, ⟨2, 10, 12⟩])]

theorem g27GrowthLeft_ok : g27GrowthLeft.exactOK g27GrowthLeftCases 13 2 = true := by decide +kernel

/-- Growth widths on the cutoff slab `[505/1656, 11/36]`. -/
def g27GrowthRight : Spec := ⟨4620, 3, 26, (NQ.ofFrac 597 10000), (NQ.ofFrac 631 10000),
  (NQ.ofFrac 11 36), (NQ.ofFrac 11381 90000), (NQ.ofFrac 149 2691), []⟩

/-- The width witnesses for each normalized two-label support of `g27GrowthRight`. -/
def g27GrowthRightCases : List (ℕ × ℕ × List ℕ × List Choice) := [
  (13, 1, [0, 3], [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨2, 7, 9⟩, ⟨2, 2, 0⟩, ⟨3, 1, 0⟩, ⟨3, 3, 0⟩,
    ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨3, 2, 0⟩, ⟨2, 4, 4⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩]),
  (13, 1, [0, 4], [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 8, 10⟩, ⟨2, 2, 0⟩, ⟨2, 1, 0⟩,
    ⟨2, 2, 0⟩, ⟨2, 4, 5⟩, ⟨2, 3, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨2, 3, 0⟩]),
  (13, 1, [0, 5], [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩, ⟨2, 1, 0⟩, ⟨2, 6, 8⟩, ⟨3, 2, 0⟩,
    ⟨4, 1, 0⟩, ⟨2, 5, 5⟩, ⟨2, 1, 0⟩, ⟨2, 3, 4⟩, ⟨2, 2, 0⟩, ⟨3, 1, 0⟩]),
  (13, 1, [0, 6], [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩, ⟨2, 9, 11⟩,
    ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨5, 1, 0⟩, ⟨3, 2, 0⟩, ⟨3, 4, 0⟩]),
  (13, 1, [0, 12], [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨4, 1, 0⟩, ⟨5, 1, 0⟩,
    ⟨2, 2, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩, ⟨3, 3, 4⟩, ⟨2, 5, 6⟩, ⟨2, 10, 12⟩])]

theorem g27GrowthRight_ok : g27GrowthRight.exactOK g27GrowthRightCases 13 2 = true := by decide +kernel

end Erdos361.Certificates.T5bSevenfold
