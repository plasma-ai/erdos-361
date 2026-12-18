module

public import Erdos361.Certificates.BandsScalar.Top
public import Erdos361.Certificates.BandsScalar.Trace020

/-! # Admissible quotient ranks and top branches from band 20 -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- The modulus paired with each certified profile and its three branches. -/
def ranks020 : List (ℕ × Profile × List Branch) :=
  [232792560,
   232792560,
   5354228880,
   5354228880].zip traces020

/-- The rank checks cover each trace in the shard. -/
theorem ranks020_traces : ranks020.map Prod.snd = traces020 := by rfl

set_option maxRecDepth 10000 in
/-- All admissible own and top ranks and the three trim bounds pass. -/
theorem ranks020_ok :
    ranks020.all (fun q => ranksOK q.1 q.2.1 && topsOK q.1 q.2.1.index q.2.2) = true := by
  decide +kernel

end Erdos361.Certificates.BandsScalar
