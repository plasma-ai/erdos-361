module

public import Erdos361.Certificates.Row3Rank.Checker

/-!
# Knots of the doubled-pair rank bound

The knots `0, 1/9, 2/17, 3/23, 3/19, 2/9, 5/19, 5/18` divide `[0, 5/18]` into cells.
Their values are in units of `1/133722`.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Row3Rank

/-- The knots of the cells, in units of `1/133722`. -/
def knots : List ℕ := [0, 14858, 15732, 17442, 21114, 29716, 35190, 37145]

/-- The cells pass with the bound `244387403/4514400000`. -/
theorem knots_ok : knotsOK 244387403 knots = true := by decide +kernel

end Erdos361.Certificates.Row3Rank
