module

public import Erdos361.Certificates.A1Rank.Checker

/-!
# Knots of the doubled-pair rank bound

The cells covering `[0, 5/18]` have knots `0, 1/9, 2/17, 2/13, 2/11, 2/9, 3/11, 5/18`,
encoded in units of `1/43758`.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.A1Rank

/-- The knots of the cells, in units of `1/43758`. -/
def knots : List ℕ := [0, 4862, 5148, 6732, 7956, 9724, 11934, 12155]

/-- The cells pass with the bound `148738089281/2743626600000`. -/
theorem knots_ok : knotsOK 148738089281 knots = true := by decide +kernel

end Erdos361.Certificates.A1Rank
