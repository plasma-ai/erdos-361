module

public import Erdos361.Certificates.Row24Signed.X7.Wedge000
public import Erdos361.Certificates.Row24Signed.X7.Wedge001
public import Erdos361.Certificates.Row24Signed.X7.Wedge002
public import Erdos361.Certificates.Row24Signed.X7.Wedge003
public import Erdos361.Certificates.Row24Signed.X7.Wedge004
public import Erdos361.Certificates.Row24Signed.X7.Wedge005
public import Erdos361.Certificates.Row24Signed.X7.Wedge006
public import Erdos361.Certificates.Row24Signed.X7.Wedge007
public import Erdos361.Certificates.Row24Signed.X7.Wedge008
public import Erdos361.Certificates.Row24Signed.X7.Wedge009
public import Erdos361.Certificates.Row24Signed.X7.Wedge010
public import Erdos361.Certificates.Row24Signed.X7.Wedge011
public import Erdos361.Certificates.Row24Signed.X7.Wedge012
public import Erdos361.Certificates.Row24Signed.X7.Wedge013
public import Erdos361.Certificates.Row24Signed.X7.Wedge014
public import Erdos361.Certificates.Row24Signed.X7.Wedge015
public import Erdos361.Certificates.Row24Signed.X7.Wedge016
public import Erdos361.Certificates.Row24Signed.X7.Wedge017
public import Erdos361.Certificates.Row24Signed.X7.Wedge018
public import Erdos361.Certificates.Row24Signed.X7.Wedge019
public import Erdos361.Certificates.Row24Signed.X7.Wedge020
public import Erdos361.Certificates.Row24Signed.X7.Wedge021
public import Erdos361.Certificates.Row24Signed.X7.Wedge022
public import Erdos361.Certificates.Row24Signed.X7.Wedge023
public import Erdos361.Certificates.Row24Signed.X7.Wedge024
public import Erdos361.Certificates.Row24Signed.X7.Wedge025
public import Erdos361.Certificates.Row24Signed.X7.Wedge026
public import Erdos361.Certificates.Row24Signed.X7.Wedge027
public import Erdos361.Certificates.Row24Signed.X7.Wedge028
public import Erdos361.Certificates.Row24Signed.X7.Wedge029
public import Erdos361.Certificates.Row24Signed.X7.Wedge030
public import Erdos361.Certificates.Row24Signed.X7.Wedge031
public import Erdos361.Certificates.Row24Signed.X7.Wedge032
public import Erdos361.Certificates.Row24Signed.X7.Wedge033
public import Erdos361.Certificates.Row24Signed.X7.Wedge034
public import Erdos361.Certificates.Row24Signed.X7.Wedge035

/-! # Indexed cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7WedgeArchive : List (X7Strip x7Types) := [
  x7Wedge0Strip,
  x7Wedge1Strip,
  x7Wedge2Strip,
  x7Wedge3Strip,
  x7Wedge4Strip,
  x7Wedge5Strip,
  x7Wedge6Strip,
  x7Wedge7Strip,
  x7Wedge8Strip,
  x7Wedge9Strip,
  x7Wedge10Strip,
  x7Wedge11Strip,
  x7Wedge12Strip,
  x7Wedge13Strip,
  x7Wedge14Strip,
  x7Wedge15Strip,
  x7Wedge16Strip,
  x7Wedge17Strip,
  x7Wedge18Strip,
  x7Wedge19Strip,
  x7Wedge20Strip,
  x7Wedge21Strip,
  x7Wedge22Strip,
  x7Wedge23Strip,
  x7Wedge24Strip,
  x7Wedge25Strip,
  x7Wedge26Strip,
  x7Wedge27Strip,
  x7Wedge28Strip,
  x7Wedge29Strip,
  x7Wedge30Strip,
  x7Wedge31Strip,
  x7Wedge32Strip,
  x7Wedge33Strip,
  x7Wedge34Strip,
  x7Wedge35Strip
]

theorem x7WedgeArchive_cells : x7WedgeArchive.map X7Strip.cell = x7WedgeCells := rfl

end Erdos361.Certificates.Row24Signed
