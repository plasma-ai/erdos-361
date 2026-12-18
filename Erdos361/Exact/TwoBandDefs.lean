module

public import Erdos361.Reciprocal.Definitions

/-! # Two bands at order seven -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The short cutoff with a possible truncation of the second band.
The deficit vanishes when the cutoff reaches the end of that band. -/
def twoBandLow (N n : ℕ) : ℕ :=
  let z := 2 * (n / 7) - N
  (3 * n + 55) / 56 + (if z ≤ 3 then 4 else if z ≤ 5 then 7 else 8) -
    (if z ≤ 3 then 0 else z)

/-- At the reflection the same truncation simply removes one term per site. -/
def twoBandHigh (N n : ℕ) : ℕ :=
  n / 2 - N + (3 * n + 55) / 56 + 1 - (2 * (n / 7) - N)

end Erdos361.Reciprocal
