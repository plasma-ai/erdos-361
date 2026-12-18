module

public import Erdos361.Certificates.BandsScalar.Top
public import Erdos361.Certificates.BandsScalar.Trace028

/-! # Admissible quotient ranks and top branches from band 28 -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- The modulus paired with each certified profile and its three branches. -/
def ranks028 : List (ℕ × Profile × List Branch) :=
  [2329089562800,
   2329089562800,
   72201776446800,
   144403552893600,
   144403552893600,
   144403552893600,
   144403552893600,
   144403552893600,
   5342931457063200,
   5342931457063200,
   5342931457063200,
   5342931457063200,
   219060189739591200,
   219060189739591200,
   9419588158802421600,
   9419588158802421600,
   9419588158802421600,
   9419588158802421600,
   442720643463713815200,
   442720643463713815200,
   3099044504245996706400,
   3099044504245996706400,
   3099044504245996706400,
   3099044504245996706400].zip traces028

/-- The rank checks cover each trace in the shard. -/
theorem ranks028_traces : ranks028.map Prod.snd = traces028 := by rfl

set_option maxRecDepth 10000 in
/-- All admissible own and top ranks and the three trim bounds pass. -/
theorem ranks028_ok :
    ranks028.all (fun q => ranksOK q.1 q.2.1 && topsOK q.1 q.2.1.index q.2.2) = true := by
  decide +kernel

end Erdos361.Certificates.BandsScalar
