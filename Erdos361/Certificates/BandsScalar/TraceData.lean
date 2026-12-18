module

public import Erdos361.Certificates.BandsScalar.Trace018
public import Erdos361.Certificates.BandsScalar.Trace019
public import Erdos361.Certificates.BandsScalar.Trace020
public import Erdos361.Certificates.BandsScalar.Trace024
public import Erdos361.Certificates.BandsScalar.Trace028
public import Erdos361.Certificates.BandsScalar.Trace052
public import Erdos361.Certificates.BandsScalar.Trace076
public import Erdos361.Certificates.BandsScalar.Trace100
public import Erdos361.Certificates.BandsScalar.Trace124
public import Erdos361.Certificates.BandsScalar.Trace148
public import Erdos361.Certificates.BandsScalar.Trace172
public import Erdos361.Certificates.BandsScalar.Trace196
public import Erdos361.Certificates.BandsScalar.Trace220
public import Erdos361.Certificates.BandsScalar.Data

/-! # Checked scalar profiles for bands 18 through 224 -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- The profile attached to each group of scalar branch records. -/
def traces : List (Profile × List Branch) :=
  traces018 ++ traces019 ++ traces020 ++ traces024 ++ traces028 ++ traces052 ++ traces076 ++ traces100 ++ traces124 ++ traces148 ++ traces172 ++ traces196 ++ traces220

/-- The checked profile records include every original band and branch. -/
theorem traces_data : traces.map (fun q => (q.1.index, q.2)) = data := by
  simp only [traces, List.map_append, traces018_data, traces019_data, traces020_data, traces024_data, traces028_data, traces052_data, traces076_data, traces100_data, traces124_data, traces148_data, traces172_data, traces196_data, traces220_data, data]

/-- All scalar profiles and frozen traces pass their arithmetic checks. -/
theorem traces_ok : traces.all (fun q => profileOK q.1 && q.2.all (traceOK q.1)) = true := by
  simp only [traces, List.all_append, traces018_ok, traces019_ok, traces020_ok, traces024_ok, traces028_ok, traces052_ok, traces076_ok, traces100_ok, traces124_ok, traces148_ok, traces172_ok, traces196_ok, traces220_ok, Bool.and_true]

end Erdos361.Certificates.BandsScalar
