module

public import Erdos361.Certificates.Row24Signed.X7.Reduce000
public import Erdos361.Certificates.Row24Signed.X7.Reduce001
public import Erdos361.Certificates.Row24Signed.X7.Reduce002
public import Erdos361.Certificates.Row24Signed.X7.Reduce003
public import Erdos361.Certificates.Row24Signed.X7.Reduce004
public import Erdos361.Certificates.Row24Signed.X7.Reduce005
public import Erdos361.Certificates.Row24Signed.X7.Reduce006
public import Erdos361.Certificates.Row24Signed.X7.Reduce007
public import Erdos361.Certificates.Row24Signed.X7.Reduce008
public import Erdos361.Certificates.Row24Signed.X7.Reduce009
public import Erdos361.Certificates.Row24Signed.X7.Reduce010
public import Erdos361.Certificates.Row24Signed.X7.Reduce011
public import Erdos361.Certificates.Row24Signed.X7.Reduce012
public import Erdos361.Certificates.Row24Signed.X7.Reduce013
public import Erdos361.Certificates.Row24Signed.X7.Reduce014
public import Erdos361.Certificates.Row24Signed.X7.Reduce015
public import Erdos361.Certificates.Row24Signed.X7.Reduce016
public import Erdos361.Certificates.Row24Signed.X7.Reduce017
public import Erdos361.Certificates.Row24Signed.X7.Reduce018
public import Erdos361.Certificates.Row24Signed.X7.Reduce019
public import Erdos361.Certificates.Row24Signed.X7.Reduce020
public import Erdos361.Certificates.Row24Signed.X7.Reduce021
public import Erdos361.Certificates.Row24Signed.X7.Reduce022
public import Erdos361.Certificates.Row24Signed.X7.Reduce023
public import Erdos361.Certificates.Row24Signed.X7.Reduce024
public import Erdos361.Certificates.Row24Signed.X7.Reduce025
public import Erdos361.Certificates.Row24Signed.X7.Reduce026
public import Erdos361.Certificates.Row24Signed.X7.Reduce027
public import Erdos361.Certificates.Row24Signed.X7.Reduce028
public import Erdos361.Certificates.Row24Signed.X7.Reduce029
public import Erdos361.Certificates.Row24Signed.X7.Reduce030
public import Erdos361.Certificates.Row24Signed.X7.Reduce031
public import Erdos361.Certificates.Row24Signed.X7.Reduce032
public import Erdos361.Certificates.Row24Signed.X7.Reduce033

/-! # Indexed cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7ReduceArchive : List (X7Strip x7NonSurvivors) := [
  x7Reduce0Strip,
  x7Reduce1Strip,
  x7Reduce2Strip,
  x7Reduce3Strip,
  x7Reduce4Strip,
  x7Reduce5Strip,
  x7Reduce6Strip,
  x7Reduce7Strip,
  x7Reduce8Strip,
  x7Reduce9Strip,
  x7Reduce10Strip,
  x7Reduce11Strip,
  x7Reduce12Strip,
  x7Reduce13Strip,
  x7Reduce14Strip,
  x7Reduce15Strip,
  x7Reduce16Strip,
  x7Reduce17Strip,
  x7Reduce18Strip,
  x7Reduce19Strip,
  x7Reduce20Strip,
  x7Reduce21Strip,
  x7Reduce22Strip,
  x7Reduce23Strip,
  x7Reduce24Strip,
  x7Reduce25Strip,
  x7Reduce26Strip,
  x7Reduce27Strip,
  x7Reduce28Strip,
  x7Reduce29Strip,
  x7Reduce30Strip,
  x7Reduce31Strip,
  x7Reduce32Strip,
  x7Reduce33Strip
]

theorem x7ReduceArchive_cells : x7ReduceArchive.map X7Strip.cell = x7ReduceCells := rfl

end Erdos361.Certificates.Row24Signed
