module

public import Erdos361.Certificates.BandsScalar.Top
public import Erdos361.Certificates.BandsScalar.Trace024

/-! # Admissible quotient ranks and top branches from band 24 -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- The modulus paired with each certified profile and its three branches. -/
def ranks024 : List (ℕ × Profile × List Branch) :=
  [26771144400,
   26771144400,
   80313433200,
   80313433200].zip traces024

/-- The rank checks cover each trace in the shard. -/
theorem ranks024_traces : ranks024.map Prod.snd = traces024 := by rfl

set_option maxRecDepth 10000 in
/-- All admissible own and top ranks and the three trim bounds pass. -/
theorem ranks024_ok :
    ranks024.all (fun q => ranksOK q.1 q.2.1 && topsOK q.1 q.2.1.index q.2.2) = true := by
  decide +kernel

end Erdos361.Certificates.BandsScalar
