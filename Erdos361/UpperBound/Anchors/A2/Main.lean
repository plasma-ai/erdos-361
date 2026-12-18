module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Cover
import Erdos361.UpperBound.Anchors.A2.Z2

/-! # Anchor A2

On eventual multiples of `420`, a least member of scale `a ∈ [1/24, 1/10]` gives
`P(23/60) ≤ 1/12`: `T7Cover` closes every scale given case B of Z2
(`A2.scaledPrefixBound_of_z2`), and the certificate `T7Z2` proves case B (`A2.z2CaseB`). -/

@[expose] public section

namespace Erdos361.A2

open Shared

/-- **Anchor A2.** On multiples of `420`, the prefix of the semigroup up to `23n/60` has at most
`(1/12 + o(1)) n` elements when the least element lies in `[(1/24 - o(1)) n, (1/10 + o(1)) n]`. -/
theorem scaledPrefixBound : ScaledPrefixBound 420 (23 / 60) (1 / 12) (1 / 24) (1 / 10) :=
  scaledPrefixBound_of_z2 z2CaseB

end Erdos361.A2
