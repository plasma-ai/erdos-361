module

public import Erdos361.Certificates.T1Affine.Checker

/-! # Rank-high names for the affine endpoint checker -/

@[expose] public section

namespace Erdos361.Certificates.RankHigh

export Affine (Gate checkList_sound)

namespace Gate

export Affine.Gate (mk rec recOn casesOn slopePos slopeNeg interceptPos interceptNeg Holds
  checkAt check check_sound noConfusionType noConfusion ctorIdx)

namespace mk

export Affine.Gate.mk (inj injEq noConfusion sizeOf_spec)

end mk

end Gate
end Erdos361.Certificates.RankHigh
