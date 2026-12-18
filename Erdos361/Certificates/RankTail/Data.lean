module

public import Erdos361.Certificates.T1Affine.Checker

/-! # The four knots of the upper-cutoff rank envelope -/

@[expose] public section

namespace Erdos361.Certificates.RankTail

open Affine

/-- The ramp minus each unpaired-rank knot bound, as an affine function of the cutoff. -/
def knots : List Gate := [
  ⟨⟨0, 0⟩, ⟨256, 1254⟩, ⟨31, 249⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 250⟩, ⟨1, 124⟩, ⟨0, 0⟩⟩,
  ⟨⟨231, 5019⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 799⟩⟩,
  ⟨⟨241, 2509⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨397, 11999⟩⟩]

/-- Every knot lies below the ramp throughout the closed cutoff cell. -/
theorem knots_ok : knots.all (Gate.check ⟨9, 21⟩ ⟨17, 35⟩) = true := by
  decide +kernel

end Erdos361.Certificates.RankTail
