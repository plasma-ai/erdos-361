module

public import Erdos361.Certificates.Cert6D.BoundedData1
public import Erdos361.Certificates.Row22Ranks.Classes

/-! # Rank bounds on the ramp for finite order batch 1 -/

@[expose] public section

namespace Erdos361.Certificates.Row22Ranks

open Cert6D

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem left1_ok :
    rankClasses.all (fun p => indices1.all (indexOKAt leftCutoff leftTarget p.1 p.2)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem right1_ok :
    rankClasses.all (fun p => indices1.all (indexOKAt rightCutoff rightTarget p.1 p.2)) = true := by
  decide +kernel

end Erdos361.Certificates.Row22Ranks
