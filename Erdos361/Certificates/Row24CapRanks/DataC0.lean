module

public import Erdos361.Certificates.Cert6D.BoundedData
public import Erdos361.Certificates.Cert6D.LargeData
public import Erdos361.Certificates.Row24CapRanks.Checker

/-!
# Rank orders of the row 24 pair cap: cell C at `s = 61/140`

The bounded-order envelope of every index of `Cert6D.indices` and the large-order
envelope of `Cert6D.rankBands` at cell C (`c = 47/100`, `a₀ = 9/500`), cutoff
`s = 61/140` and target `3/28`.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24CapRanks

open Cert6D

/-- Every bounded order passes at cell C, `s = 61/140`. -/
theorem indicesC0_ok : indices.all (rankOK ⟨61, 139⟩ ⟨3, 27⟩ ⟨9, 499⟩ ⟨47, 99⟩) = true := by
  decide +kernel

/-- The large-order bands pass at cell C, `s = 61/140`. -/
theorem bandsC0_ok :
    bandsOK ⟨61, 139⟩ ⟨3, 27⟩ ⟨9, 499⟩ ⟨47, 99⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

end Erdos361.Certificates.Row24CapRanks
