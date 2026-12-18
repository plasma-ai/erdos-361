module

public import Erdos361.Exact.TenRoundHighDefs

/-!
# Empty pairs in the third and fourth bands

Write n = 10U = 9V + 3r and t = V - U. Each band splits at
jU + ⌊t/2⌋. The transfer from bands one and three to band four
requires the wider margin at the fourth band.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Empty pairs on the lower side of band three or four. -/
def fourthTwoH (A : Finset ℕ) (U t D j : ℕ) : ℕ :=
  tenRoundHighEmpty A U (j * U - (if j = 3 then 10 * D else 20 * D)) (j * U + t / 2)

/-- Empty pairs on the upper side of band three or four. -/
def fourthTwoK (A : Finset ℕ) (U V t D j : ℕ) : ℕ :=
  tenRoundHighEmpty A U (j * U + t / 2 + 1) (j * V + (if j = 3 then 10 * D else 20 * D))

end Erdos361.Reciprocal
