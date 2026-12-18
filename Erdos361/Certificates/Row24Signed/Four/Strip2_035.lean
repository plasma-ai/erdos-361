module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_35 : Cell := ⟨(22432 / 50625), (3829 / 8640), (168983 / 3400000), (1539 / 13600), (-29926329 / 374000000), (3096441 / 7480000), 1⟩

def fourEntry960 : ClassEvidence := .empty [(1, (1136376000 / 1111192087)), (2, (2937600000 / 1111192087)), (6, (1468800000 / 1111192087)), (7, (1468800000 / 1111192087)), (10, (1468800000 / 1111192087))]

def fourEntry961 : ClassEvidence := .empty [(1, (8640 / 4811)), (6, (8640 / 4811)), (7, (8640 / 4811)), (11, (8640 / 4811))]

def fourEntry962 : ClassEvidence := fourEntry961

def fourEntry963 : ClassEvidence := .empty [(1, (295334251200 / 56540685311)), (3, (29376000000 / 5140062301)), (6, (14688000000 / 5140062301)), (7, (14688000000 / 5140062301)), (12, (14688000000 / 5140062301))]

def fourEntry964 : ClassEvidence := fourEntry963

def fourEntry965 : ClassEvidence := .empty [(1, (214550251200 / 11557835311)), (3, (29376000000 / 1050712301)), (6, (7344000000 / 1050712301)), (7, (7344000000 / 1050712301)), (13, (7344000000 / 1050712301))]

def fourEntry966 : ClassEvidence := fourEntry965

def fourEntry967 : ClassEvidence := .empty [(0, (436456046250 / 5127911603)), (3, (133650000000 / 301641859)), (4, (178200000000 / 301641859)), (5, (33412500000 / 301641859)), (13, (5568750000 / 301641859))]

def fourEntry968 : ClassEvidence := fourEntry967

def fourEntry969 : ClassEvidence := .empty [(0, (436456046250 / 5127911603)), (3, (133650000000 / 301641859)), (4, (178200000000 / 301641859)), (5, (33412500000 / 301641859)), (13, (5568750000 / 301641859))]

def fourEntry970 : ClassEvidence := fourEntry969

def fourEntry971 : ClassEvidence := .empty [(0, (436456046250 / 5127911603)), (3, (133650000000 / 301641859)), (4, (178200000000 / 301641859)), (5, (33412500000 / 301641859)), (13, (5568750000 / 301641859))]

def fourStrip2_35Cases : ℕ → ClassEvidence
  | 1 => fourEntry960
  | 2 => fourEntry961
  | 3 => fourEntry962
  | 4 => fourEntry963
  | 5 => fourEntry964
  | 6 => fourEntry965
  | 7 => fourEntry966
  | 8 => fourEntry967
  | 9 => fourEntry968
  | 10 => fourEntry969
  | 11 => fourEntry970
  | 12 => fourEntry971
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry960_representative_ok :
    fourEntry960.ok (fourStrip2_35.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry961_representative_ok :
    fourEntry961.ok (fourStrip2_35.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry963_representative_ok :
    fourEntry963.ok (fourStrip2_35.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry965_representative_ok :
    fourEntry965.ok (fourStrip2_35.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry967_representative_ok :
    fourEntry967.ok (fourStrip2_35.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry969_representative_ok :
    fourEntry969.ok (fourStrip2_35.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry971_representative_ok :
    fourEntry971.ok (fourStrip2_35.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_35Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_35Cases h).ok (fourStrip2_35.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry960_representative_ok
  · exact fourEntry961_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry961
      (c := fourStrip2_35.withThreshold 3) (c' := fourStrip2_35.withThreshold 2) (r := 2) rfl
      fourEntry961_representative_ok
  · exact fourEntry963_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry963
      (c := fourStrip2_35.withThreshold 5) (c' := fourStrip2_35.withThreshold 4) (r := 2) rfl
      fourEntry963_representative_ok
  · exact fourEntry965_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry965
      (c := fourStrip2_35.withThreshold 7) (c' := fourStrip2_35.withThreshold 6) (r := 2) rfl
      fourEntry965_representative_ok
  · exact fourEntry967_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry967
      (c := fourStrip2_35.withThreshold 9) (c' := fourStrip2_35.withThreshold 8) (r := 2) rfl
      fourEntry967_representative_ok
  · exact fourEntry969_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry969
      (c := fourStrip2_35.withThreshold 11) (c' := fourStrip2_35.withThreshold 10) (r := 2) rfl
      fourEntry969_representative_ok
  · exact fourEntry971_representative_ok

def checkedFourStrip2_35 : CheckedFourStrip := ⟨fourStrip2_35, 2, fourStrip2_35Cases, fourStrip2_35Cases_ok⟩

end Erdos361.Certificates.Row24Signed
