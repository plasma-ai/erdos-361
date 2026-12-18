module

public import Erdos361.Certificates.LowBandsResidual.Band5Cells27

/-! # Checked band-five intervals through order 27 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open BandsScalar (real)

def band5DivergingCells27_18 : List Band5Cell27 :=
  [⟨⟨⟨19, 335⟩, ⟨115, 2015⟩, 3⟩, .terminal ⟨1, 5, 4, 29, ⟨36, 28⟩, ⟨15, 7⟩⟩⟩,
    ⟨⟨⟨115, 2015⟩, ⟨29, 503⟩, 3⟩, .terminal ⟨1, 5, 5, 32, ⟨5, 3⟩, ⟨15, 7⟩⟩⟩,
    ⟨⟨⟨29, 503⟩, ⟨233, 4031⟩, 3⟩, .terminal ⟨1, 5, 5, 32, ⟨5, 3⟩, ⟨15, 7⟩⟩⟩,
    ⟨⟨⟨233, 4031⟩, ⟨13, 223⟩, 3⟩, .terminal ⟨1, 5, 5, 32, ⟨5, 3⟩, ⟨15, 7⟩⟩⟩,
    ⟨⟨⟨13, 223⟩, ⟨59, 1007⟩, 3⟩, .terminal ⟨1, 5, 5, 32, ⟨5, 3⟩, ⟨15, 7⟩⟩⟩,
    ⟨⟨⟨59, 1007⟩, ⟨5, 83⟩, 3⟩, .terminal ⟨0, 4, 4, 38, ⟨36, 30⟩, ⟨3, 1⟩⟩⟩,
    ⟨⟨⟨5, 83⟩, ⟨31, 503⟩, 3⟩, .donor 0 ⟨0, 5, 1, 29, ⟨33, 28⟩, ⟨3, 1⟩⟩⟩,
    ⟨⟨⟨31, 503⟩, ⟨1, 15⟩, 3⟩, .donor 1 ⟨1, 7, 2, 29, ⟨36, 28⟩, ⟨15, 7⟩⟩⟩,
    ⟨⟨⟨1, 15⟩, ⟨253, 4031⟩, 3⟩, .terminal ⟨0, 5, 1, 29, ⟨33, 28⟩, ⟨3, 1⟩⟩⟩,
    ⟨⟨⟨253, 4031⟩, ⟨4, 62⟩, 3⟩, .plain⟩,
    ⟨⟨⟨4, 62⟩, ⟨1, 13⟩, 2⟩, .plain⟩,
    ⟨⟨⟨1, 13⟩, ⟨19, 251⟩, 2⟩, .terminal ⟨0, 3, 4, 29, ⟨34, 28⟩, ⟨13, 7⟩⟩⟩,
    ⟨⟨⟨19, 251⟩, ⟨5, 62⟩, 2⟩, .terminal ⟨0, 2, 6, 35, ⟨34, 28⟩, ⟨14, 8⟩⟩⟩,
    ⟨⟨⟨5, 62⟩, ⟨41, 503⟩, 2⟩, .terminal ⟨0, 5, 1, 29, ⟨33, 28⟩, ⟨3, 1⟩⟩⟩,
    ⟨⟨⟨41, 503⟩, ⟨83, 1007⟩, 2⟩, .terminal ⟨0, 5, 1, 29, ⟨33, 28⟩, ⟨3, 1⟩⟩⟩,
    ⟨⟨⟨83, 1007⟩, ⟨1, 11⟩, 2⟩, .terminal ⟨0, 5, 1, 29, ⟨33, 28⟩, ⟨3, 1⟩⟩⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem band5DivergingCells27_18_checked :
    band5DivergingCells27_18.all (Band5Cell27.check false) = true := by
  decide +kernel

def band5DivergingCells27_19 : List Band5Cell27 :=
  [⟨⟨⟨1, 11⟩, ⟨169, 2015⟩, 2⟩, .terminal ⟨0, 5, 1, 29, ⟨33, 28⟩, ⟨3, 1⟩⟩⟩,
    ⟨⟨⟨169, 2015⟩, ⟨85, 1007⟩, 2⟩, .terminal ⟨0, 4, 3, 29, ⟨34, 28⟩, ⟨13, 7⟩⟩⟩,
    ⟨⟨⟨85, 1007⟩, ⟨19, 223⟩, 2⟩, .terminal ⟨0, 4, 3, 29, ⟨34, 28⟩, ⟨13, 7⟩⟩⟩,
    ⟨⟨⟨19, 223⟩, ⟨43, 503⟩, 2⟩, .terminal ⟨0, 4, 3, 29, ⟨34, 28⟩, ⟨13, 7⟩⟩⟩,
    ⟨⟨⟨43, 503⟩, ⟨173, 2015⟩, 2⟩, .terminal ⟨0, 4, 3, 29, ⟨34, 28⟩, ⟨13, 7⟩⟩⟩,
    ⟨⟨⟨173, 2015⟩, ⟨29, 335⟩, 2⟩, .terminal ⟨0, 4, 3, 29, ⟨34, 28⟩, ⟨13, 7⟩⟩⟩,
    ⟨⟨⟨29, 335⟩, ⟨11, 125⟩, 2⟩, .donor 2 ⟨0, 5, 1, 29, ⟨33, 28⟩, ⟨3, 1⟩⟩⟩,
    ⟨⟨⟨11, 125⟩, ⟨5, 55⟩, 2⟩, .donor 3 ⟨0, 5, 1, 29, ⟨33, 28⟩, ⟨3, 1⟩⟩⟩,
    ⟨⟨⟨5, 55⟩, ⟨23, 251⟩, 2⟩, .donor 4 ⟨0, 5, 1, 29, ⟨33, 28⟩, ⟨3, 1⟩⟩⟩,
    ⟨⟨⟨23, 251⟩, ⟨2, 20⟩, 2⟩, .donor 5 ⟨0, 5, 1, 29, ⟨33, 28⟩, ⟨3, 1⟩⟩⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem band5DivergingCells27_19_checked :
    band5DivergingCells27_19.all (Band5Cell27.check false) = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsResidual
