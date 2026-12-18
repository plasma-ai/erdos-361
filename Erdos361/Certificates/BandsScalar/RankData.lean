module

public import Erdos361.Certificates.BandsScalar.Rank018
public import Erdos361.Certificates.BandsScalar.Rank019
public import Erdos361.Certificates.BandsScalar.Rank020
public import Erdos361.Certificates.BandsScalar.Rank024
public import Erdos361.Certificates.BandsScalar.Rank028
public import Erdos361.Certificates.BandsScalar.Rank052
public import Erdos361.Certificates.BandsScalar.Rank076
public import Erdos361.Certificates.BandsScalar.Rank100
public import Erdos361.Certificates.BandsScalar.Rank124
public import Erdos361.Certificates.BandsScalar.Rank148
public import Erdos361.Certificates.BandsScalar.Rank172
public import Erdos361.Certificates.BandsScalar.Rank196
public import Erdos361.Certificates.BandsScalar.Rank220
public import Erdos361.Certificates.BandsScalar.TraceData

/-! # Certified scalar quotient ranks on bands 18 through 224 -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- All the quotient-rank certificates indexed by the corresponding profile and branches. -/
def ranks : List (ℕ × Profile × List Branch) :=
  ranks018 ++ ranks019 ++ ranks020 ++ ranks024 ++ ranks028 ++ ranks052 ++ ranks076 ++ ranks100 ++ ranks124 ++ ranks148 ++ ranks172 ++ ranks196 ++ ranks220

/-- Every profile and branch list occurs with a checked rank modulus. -/
theorem ranks_traces : ranks.map Prod.snd = traces := by
  simp only [ranks, List.map_append, ranks018_traces, ranks019_traces, ranks020_traces, ranks024_traces, ranks028_traces, ranks052_traces, ranks076_traces, ranks100_traces, ranks124_traces, ranks148_traces, ranks172_traces, ranks196_traces, ranks220_traces, traces]

/-- Every rank modulus, quotient cap, top alternative and trim check passes. -/
theorem ranks_ok :
    ranks.all (fun q => ranksOK q.1 q.2.1 && topsOK q.1 q.2.1.index q.2.2) = true := by
  simp only [ranks, List.all_append, ranks018_ok, ranks019_ok, ranks020_ok, ranks024_ok, ranks028_ok, ranks052_ok, ranks076_ok, ranks100_ok, ranks124_ok, ranks148_ok, ranks172_ok, ranks196_ok, ranks220_ok, Bool.and_true]

end Erdos361.Certificates.BandsScalar
