module

public import Erdos361.Certificates.Cert6D.BoundedData
public import Erdos361.Certificates.Cert6D.LargeData
public import Erdos361.Certificates.Row24CapRanks.Checker

/-!
# Rank orders of the row 24 pair cap: cell B at `s = 61/140`

The bounded-order envelope of every index of `Cert6D.indices` and the large-order
envelope of `Cert6D.rankBands` at cell B (`c = 7/15`, `a₀ = 3/400`), cutoff
`s = 61/140` and target `3/28`.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24CapRanks

open Cert6D

/-- Every bounded order passes at cell B, `s = 61/140`. -/
theorem indicesB0_ok : indices.all (rankOK ⟨61, 139⟩ ⟨3, 27⟩ ⟨3, 399⟩ ⟨7, 14⟩) = true := by
  decide +kernel

/-- The large-order bands pass at cell B, `s = 61/140`. -/
theorem bandsB0_ok :
    bandsOK ⟨61, 139⟩ ⟨3, 27⟩ ⟨3, 399⟩ ⟨7, 14⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

end Erdos361.Certificates.Row24CapRanks
