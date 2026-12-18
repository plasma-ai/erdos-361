module

public import Erdos361.Certificates.BandsScalar.Top
public import Erdos361.Certificates.BandsScalar.Trace220

/-! # Admissible quotient ranks and top branches from band 220 -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- The modulus paired with each certified profile and its three branches. -/
def ranks220 : List (ℕ × Profile × List Branch) :=
  [71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000,
   71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000,
   15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000,
   15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000,
   15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000].zip traces220

/-- The rank checks cover each trace in the shard. -/
theorem ranks220_traces : ranks220.map Prod.snd = traces220 := by rfl

set_option maxRecDepth 10000 in
/-- All admissible own and top ranks and the three trim bounds pass. -/
theorem ranks220_ok :
    ranks220.all (fun q => ranksOK q.1 q.2.1 && topsOK q.1 q.2.1.index q.2.2) = true := by
  decide +kernel

end Erdos361.Certificates.BandsScalar
