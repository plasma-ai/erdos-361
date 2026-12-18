module

public import Erdos361.Certificates.LowBandsResidual.Band5Profile27
public import Erdos361.Certificates.BandsScalar.StairSound

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar

def band5Through27TinyBranch (fixed : Bool) : Branch :=
  ⟨band5TopCap fixed, band5StripCap fixed, NQ.ofFrac 1 672, NQ.ofFrac 1 672,
    cond fixed ⟨826757804352433, 34471700994931199⟩ ⟨817287556826353, 34471700994931199⟩,
    cond fixed ⟨31, 207⟩ ⟨11, 79⟩, []⟩

theorem band5Through27Stair (fixed : Bool) :
    stairOK profile5Through27 (band5Through27TinyBranch fixed) = true := by
  cases fixed <;> decide +kernel

end Erdos361.Certificates.LowBandsResidual
