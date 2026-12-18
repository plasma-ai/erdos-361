module

public import Erdos361.Certificates.T4Generator.Donor
public import Erdos361.Certificates.T4Generator.DonorRuns1
public import Erdos361.Certificates.T4Generator.DonorRuns2
public import Erdos361.Certificates.T4Generator.DonorRuns3
public import Erdos361.Certificates.T4Generator.DonorRuns4
public import Erdos361.Certificates.T4Generator.DonorRuns5
public import Erdos361.Certificates.T4Generator.DonorRuns6
public import Erdos361.Certificates.T4Generator.DonorRuns7
public import Erdos361.Certificates.T4Generator.DonorRuns8
public import Erdos361.Certificates.T4Generator.DonorRuns9
public import Erdos361.Certificates.T4Generator.DonorRuns10
public import Erdos361.Certificates.T4Generator.DonorRuns11

/-! # The donor leaves of the ledger runs

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- `anchor5220` has no donor leaves. -/
theorem anchor5220_donorsOK : runDonorsOK anchor5220 (List.replicate 40 []) = true := by
  decide +kernel

/-- `anchor4170` has no donor leaves. -/
theorem anchor4170_donorsOK : runDonorsOK anchor4170 (List.replicate 7 []) = true := by
  decide +kernel

/-- `anchor4171` has no donor leaves. -/
theorem anchor4171_donorsOK : runDonorsOK anchor4171 (List.replicate 30 []) = true := by
  decide +kernel

/-- `repair4170` has no donor leaves. -/
theorem repair4170_donorsOK : runDonorsOK repair4170 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first11` has no donor leaves. -/
theorem first11_donorsOK : runDonorsOK first11 (List.replicate 3 []) = true := by
  decide +kernel

/-- `first1Refine10` has no donor leaves. -/
theorem first1Refine10_donorsOK : runDonorsOK first1Refine10 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first1Refine20` has no donor leaves. -/
theorem first1Refine20_donorsOK : runDonorsOK first1Refine20 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first1Refine30` has no donor leaves. -/
theorem first1Refine30_donorsOK : runDonorsOK first1Refine30 (List.replicate 2 []) = true := by
  decide +kernel

/-- `first1Refine40` has no donor leaves. -/
theorem first1Refine40_donorsOK : runDonorsOK first1Refine40 (List.replicate 2 []) = true := by
  decide +kernel

/-- `first1Refine50` has no donor leaves. -/
theorem first1Refine50_donorsOK : runDonorsOK first1Refine50 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first1Refine60` has no donor leaves. -/
theorem first1Refine60_donorsOK : runDonorsOK first1Refine60 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first21` has no donor leaves. -/
theorem first21_donorsOK : runDonorsOK first21 (List.replicate 4 []) = true := by
  decide +kernel

/-- `first2Refine10` has no donor leaves. -/
theorem first2Refine10_donorsOK : runDonorsOK first2Refine10 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first2Refine20` has no donor leaves. -/
theorem first2Refine20_donorsOK : runDonorsOK first2Refine20 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first2Refine30` has no donor leaves. -/
theorem first2Refine30_donorsOK : runDonorsOK first2Refine30 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first2Refine40` has no donor leaves. -/
theorem first2Refine40_donorsOK : runDonorsOK first2Refine40 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first31` has no donor leaves. -/
theorem first31_donorsOK : runDonorsOK first31 (List.replicate 3 []) = true := by
  decide +kernel

/-- `first3Refine10` has no donor leaves. -/
theorem first3Refine10_donorsOK : runDonorsOK first3Refine10 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first3Refine20` has no donor leaves. -/
theorem first3Refine20_donorsOK : runDonorsOK first3Refine20 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first3Refine30` has no donor leaves. -/
theorem first3Refine30_donorsOK : runDonorsOK first3Refine30 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first3Refine40` has no donor leaves. -/
theorem first3Refine40_donorsOK : runDonorsOK first3Refine40 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first3Refine50` has no donor leaves. -/
theorem first3Refine50_donorsOK : runDonorsOK first3Refine50 (List.replicate 1 []) = true := by
  decide +kernel

/-- `first3Refine60` has no donor leaves. -/
theorem first3Refine60_donorsOK : runDonorsOK first3Refine60 (List.replicate 1 []) = true := by
  decide +kernel

/-- `middle3Refine10` has no donor leaves. -/
theorem middle3Refine10_donorsOK : runDonorsOK middle3Refine10 (List.replicate 4 []) = true := by
  decide +kernel

/-- `middle41` has no donor leaves. -/
theorem middle41_donorsOK : runDonorsOK middle41 (List.replicate 13 []) = true := by
  decide +kernel

/-- `middle4Refine30` has no donor leaves. -/
theorem middle4Refine30_donorsOK : runDonorsOK middle4Refine30 (List.replicate 1 []) = true := by
  decide +kernel

/-- `middle4Refine40` has no donor leaves. -/
theorem middle4Refine40_donorsOK : runDonorsOK middle4Refine40 (List.replicate 1 []) = true := by
  decide +kernel

/-- `leftCollarRepair0` has no donor leaves. -/
theorem leftCollarRepair0_donorsOK : runDonorsOK leftCollarRepair0 (List.replicate 1 []) = true := by
  decide +kernel

/-- `outer10` has no donor leaves. -/
theorem outer10_donorsOK : runDonorsOK outer10 (List.replicate 6 []) = true := by
  decide +kernel

/-- `outer20` has no donor leaves. -/
theorem outer20_donorsOK : runDonorsOK outer20 (List.replicate 6 []) = true := by
  decide +kernel

/-- `outer40` has no donor leaves. -/
theorem outer40_donorsOK : runDonorsOK outer40 (List.replicate 6 []) = true := by
  decide +kernel

/-- `outer50` has no donor leaves. -/
theorem outer50_donorsOK : runDonorsOK outer50 (List.replicate 5 []) = true := by
  decide +kernel

/-- `outer60` has no donor leaves. -/
theorem outer60_donorsOK : runDonorsOK outer60 (List.replicate 3 []) = true := by
  decide +kernel

/-- `outer70` has no donor leaves. -/
theorem outer70_donorsOK : runDonorsOK outer70 (List.replicate 3 []) = true := by
  decide +kernel

/-- `high10` has no donor leaves. -/
theorem high10_donorsOK : runDonorsOK high10 (List.replicate 5 []) = true := by
  decide +kernel

/-- `high20` has no donor leaves. -/
theorem high20_donorsOK : runDonorsOK high20 (List.replicate 4 []) = true := by
  decide +kernel

/-- `high30` has no donor leaves. -/
theorem high30_donorsOK : runDonorsOK high30 (List.replicate 3 []) = true := by
  decide +kernel

/-- Every ledger run has checked donor data. -/
theorem ledgerRuns_donorsOK : ∀ r ∈ ledgerRuns, ∃ dss, runDonorsOK r dss = true := by
  simp only [ledgerRuns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  exact ⟨⟨_, anchor5220_donorsOK⟩,
    ⟨_, anchor4170_donorsOK⟩,
    ⟨_, anchor4171_donorsOK⟩,
    ⟨_, repair4170_donorsOK⟩,
    ⟨_, whole19800_donorsOK⟩,
    ⟨_, whole19801_donorsOK⟩,
    ⟨_, between6430_donorsOK⟩,
    ⟨_, betweenEnd0_donorsOK⟩,
    ⟨_, first10_donorsOK⟩,
    ⟨_, first11_donorsOK⟩,
    ⟨_, first12_donorsOK⟩,
    ⟨_, first1Refine10_donorsOK⟩,
    ⟨_, first1Refine20_donorsOK⟩,
    ⟨_, first1Refine30_donorsOK⟩,
    ⟨_, first1Refine40_donorsOK⟩,
    ⟨_, first1Refine50_donorsOK⟩,
    ⟨_, first1Refine60_donorsOK⟩,
    ⟨_, first20_donorsOK⟩,
    ⟨_, first21_donorsOK⟩,
    ⟨_, first22_donorsOK⟩,
    ⟨_, first2Refine10_donorsOK⟩,
    ⟨_, first2Refine20_donorsOK⟩,
    ⟨_, first2Refine30_donorsOK⟩,
    ⟨_, first2Refine40_donorsOK⟩,
    ⟨_, first30_donorsOK⟩,
    ⟨_, first31_donorsOK⟩,
    ⟨_, first32_donorsOK⟩,
    ⟨_, first3Refine10_donorsOK⟩,
    ⟨_, first3Refine20_donorsOK⟩,
    ⟨_, first3Refine30_donorsOK⟩,
    ⟨_, first3Refine40_donorsOK⟩,
    ⟨_, first3Refine50_donorsOK⟩,
    ⟨_, first3Refine60_donorsOK⟩,
    ⟨_, middle10_donorsOK⟩,
    ⟨_, middle20_donorsOK⟩,
    ⟨_, middle21_donorsOK⟩,
    ⟨_, middle22_donorsOK⟩,
    ⟨_, middle2Refine10_donorsOK⟩,
    ⟨_, middle2Refine20_donorsOK⟩,
    ⟨_, middle30_donorsOK⟩,
    ⟨_, middle31_donorsOK⟩,
    ⟨_, middle3Refine10_donorsOK⟩,
    ⟨_, middle3Refine20_donorsOK⟩,
    ⟨_, middle40_donorsOK⟩,
    ⟨_, middle41_donorsOK⟩,
    ⟨_, middle42_donorsOK⟩,
    ⟨_, middle4Refine10_donorsOK⟩,
    ⟨_, middle4Refine20_donorsOK⟩,
    ⟨_, middle4Refine30_donorsOK⟩,
    ⟨_, middle4Refine40_donorsOK⟩,
    ⟨_, middle50_donorsOK⟩,
    ⟨_, middle51_donorsOK⟩,
    ⟨_, middle5Refine10_donorsOK⟩,
    ⟨_, middle5Refine20_donorsOK⟩,
    ⟨_, leftCollar0_donorsOK⟩,
    ⟨_, leftCollar1_donorsOK⟩,
    ⟨_, leftCollarRepair0_donorsOK⟩,
    ⟨_, outer10_donorsOK⟩,
    ⟨_, outer20_donorsOK⟩,
    ⟨_, outer30_donorsOK⟩,
    ⟨_, outer40_donorsOK⟩,
    ⟨_, outer50_donorsOK⟩,
    ⟨_, outer60_donorsOK⟩,
    ⟨_, outer70_donorsOK⟩,
    ⟨_, high10_donorsOK⟩,
    ⟨_, high20_donorsOK⟩,
    ⟨_, high30_donorsOK⟩⟩

end Erdos361.Certificates.T4Generator
