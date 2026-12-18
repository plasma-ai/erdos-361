module

public import Erdos361.Certificates.Row16G15Rank.Checker

/-! # The finite unit score is checked at the two ordinary half-pair endpoints -/

@[expose] public section

namespace Erdos361.Certificates.Row16G15Rank

/-- All admissible odd quotient orders between 11 and 42. -/
def orders : List ℕ := [11, 13, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41]

/-- Each unit score passes after rescaling at both endpoints. -/
theorem unit_ok :
    orders.all (fun e => unitOK e ⟨11, 39⟩ && unitOK e ⟨19, 59⟩) = true := by
  decide +kernel

end Erdos361.Certificates.Row16G15Rank
