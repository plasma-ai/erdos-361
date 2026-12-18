module

public import Erdos361.Exact.FourthProfileElevenRunsData
public import Erdos361.Certificates.T4Generator.DonorRuns4
public import Erdos361.Certificates.T4Generator.DonorRuns10

/-!
# The four strict endpoint runs on the order-eleven ramp

Both the ordinary and donor leaves close at the reduced benchmark.
The donor checks use the reduced floors in the prefix rows and in
every translated Lev interval.
-/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem leftCollar0_reduced_ok : runOK (reducedRun leftCollar0) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem leftCollar0_reduced_donorsOK :
    runDonorsOK (reducedRun leftCollar0) (reducedDonors leftCollar0Donors) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem leftCollar1_reduced_ok : runOK (reducedRun leftCollar1) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem leftCollar1_reduced_donorsOK :
    runDonorsOK (reducedRun leftCollar1) (reducedDonors leftCollar1Donors) = true := by
  decide +kernel

theorem leftCollarRepair0_reduced_ok : runOK (reducedRun leftCollarRepair0) = true := by
  decide +kernel

theorem leftCollarRepair0_reduced_donorsOK :
    runDonorsOK (reducedRun leftCollarRepair0) (List.replicate 1 []) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem middle10_reduced_ok : runOK (reducedRun middle10) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem middle10_reduced_donorsOK :
    runDonorsOK (reducedRun middle10) (reducedDonors middle10Donors) = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
