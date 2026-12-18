module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_72 : Cell := ⟨(14983 / 33750), (13429 / 30240), (-3740721 / 46750000), (3096441 / 7480000), (-27091639 / 187000000), (8442873 / 14960000), 1⟩

def fourEntry1404 : ClassEvidence := .empty [(1, (13900874400 / 61682958359)), (2, (14688000000 / 5607541669)), (6, (7344000000 / 5607541669)), (7, (7344000000 / 5607541669)), (10, (7344000000 / 5607541669))]

def fourEntry1405 : ClassEvidence := .empty [(1, (30240 / 16811)), (6, (30240 / 16811)), (7, (30240 / 16811)), (11, (30240 / 16811))]

def fourEntry1406 : ClassEvidence := fourEntry1405

def fourEntry1407 : ClassEvidence := .empty [(1, (2407538397600 / 389535157759)), (3, (205632000000 / 35412287069)), (6, (102816000000 / 35412287069)), (7, (102816000000 / 35412287069)), (12, (102816000000 / 35412287069))]

def fourEntry1408 : ClassEvidence := fourEntry1407

def fourEntry1409 : ClassEvidence := .empty [(1, (1842050397600 / 75169457759)), (3, (205632000000 / 6833587069)), (6, (51408000000 / 6833587069)), (7, (51408000000 / 6833587069)), (13, (51408000000 / 6833587069))]

def fourEntry1410 : ClassEvidence := fourEntry1409

def fourEntry1411 : ClassEvidence := .empty [(0, (63159108750 / 768677423)), (3, (89100000000 / 45216319)), (4, (118800000000 / 45216319)), (5, (22275000000 / 45216319)), (13, (3712500000 / 45216319))]

def fourEntry1412 : ClassEvidence := fourEntry1411

def fourEntry1413 : ClassEvidence := .empty [(0, (63159108750 / 768677423)), (3, (89100000000 / 45216319)), (4, (118800000000 / 45216319)), (5, (22275000000 / 45216319)), (13, (3712500000 / 45216319))]

def fourEntry1414 : ClassEvidence := fourEntry1413

def fourEntry1415 : ClassEvidence := .empty [(0, (63159108750 / 768677423)), (3, (89100000000 / 45216319)), (4, (118800000000 / 45216319)), (5, (22275000000 / 45216319)), (13, (3712500000 / 45216319))]

def fourStrip2_72Cases : ℕ → ClassEvidence
  | 1 => fourEntry1404
  | 2 => fourEntry1405
  | 3 => fourEntry1406
  | 4 => fourEntry1407
  | 5 => fourEntry1408
  | 6 => fourEntry1409
  | 7 => fourEntry1410
  | 8 => fourEntry1411
  | 9 => fourEntry1412
  | 10 => fourEntry1413
  | 11 => fourEntry1414
  | 12 => fourEntry1415
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1404_representative_ok :
    fourEntry1404.ok (fourStrip2_72.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1405_representative_ok :
    fourEntry1405.ok (fourStrip2_72.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1407_representative_ok :
    fourEntry1407.ok (fourStrip2_72.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1409_representative_ok :
    fourEntry1409.ok (fourStrip2_72.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1411_representative_ok :
    fourEntry1411.ok (fourStrip2_72.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1413_representative_ok :
    fourEntry1413.ok (fourStrip2_72.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1415_representative_ok :
    fourEntry1415.ok (fourStrip2_72.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_72Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_72Cases h).ok (fourStrip2_72.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1404_representative_ok
  · exact fourEntry1405_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1405
      (c := fourStrip2_72.withThreshold 3) (c' := fourStrip2_72.withThreshold 2) (r := 2) rfl
      fourEntry1405_representative_ok
  · exact fourEntry1407_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1407
      (c := fourStrip2_72.withThreshold 5) (c' := fourStrip2_72.withThreshold 4) (r := 2) rfl
      fourEntry1407_representative_ok
  · exact fourEntry1409_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1409
      (c := fourStrip2_72.withThreshold 7) (c' := fourStrip2_72.withThreshold 6) (r := 2) rfl
      fourEntry1409_representative_ok
  · exact fourEntry1411_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1411
      (c := fourStrip2_72.withThreshold 9) (c' := fourStrip2_72.withThreshold 8) (r := 2) rfl
      fourEntry1411_representative_ok
  · exact fourEntry1413_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1413
      (c := fourStrip2_72.withThreshold 11) (c' := fourStrip2_72.withThreshold 10) (r := 2) rfl
      fourEntry1413_representative_ok
  · exact fourEntry1415_representative_ok

def checkedFourStrip2_72 : CheckedFourStrip := ⟨fourStrip2_72, 2, fourStrip2_72Cases, fourStrip2_72Cases_ok⟩

end Erdos361.Certificates.Row24Signed
