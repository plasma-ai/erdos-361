module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_71 : Cell := ⟨(14983 / 33750), (13429 / 30240), (422483 / 8500000), (1539 / 13600), (-3740721 / 46750000), (3096441 / 7480000), 1⟩

def fourEntry1392 : ClassEvidence := .empty [(1, (19886580000 / 19427931059)), (2, (51408000000 / 19427931059)), (6, (25704000000 / 19427931059)), (7, (25704000000 / 19427931059)), (10, (25704000000 / 19427931059))]

def fourEntry1393 : ClassEvidence := .empty [(1, (30240 / 16811)), (6, (30240 / 16811)), (7, (30240 / 16811)), (11, (30240 / 16811))]

def fourEntry1394 : ClassEvidence := fourEntry1393

def fourEntry1395 : ClassEvidence := .empty [(1, (1033669879200 / 196950691487)), (3, (102816000000 / 17904608317)), (6, (51408000000 / 17904608317)), (7, (51408000000 / 17904608317)), (12, (51408000000 / 17904608317))]

def fourEntry1396 : ClassEvidence := fourEntry1395

def fourEntry1397 : ClassEvidence := .empty [(1, (750925879200 / 39767841487)), (3, (102816000000 / 3615258317)), (6, (25704000000 / 3615258317)), (7, (25704000000 / 3615258317)), (13, (25704000000 / 3615258317))]

def fourEntry1398 : ClassEvidence := fourEntry1397

def fourEntry1399 : ClassEvidence := .empty [(0, (145485348750 / 1830303691)), (3, (44550000000 / 107664923)), (4, (59400000000 / 107664923)), (5, (11137500000 / 107664923)), (13, (1856250000 / 107664923))]

def fourEntry1400 : ClassEvidence := fourEntry1399

def fourEntry1401 : ClassEvidence := .empty [(0, (145485348750 / 1830303691)), (3, (44550000000 / 107664923)), (4, (59400000000 / 107664923)), (5, (11137500000 / 107664923)), (13, (1856250000 / 107664923))]

def fourEntry1402 : ClassEvidence := fourEntry1401

def fourEntry1403 : ClassEvidence := .empty [(0, (145485348750 / 1830303691)), (3, (44550000000 / 107664923)), (4, (59400000000 / 107664923)), (5, (11137500000 / 107664923)), (13, (1856250000 / 107664923))]

def fourStrip2_71Cases : ℕ → ClassEvidence
  | 1 => fourEntry1392
  | 2 => fourEntry1393
  | 3 => fourEntry1394
  | 4 => fourEntry1395
  | 5 => fourEntry1396
  | 6 => fourEntry1397
  | 7 => fourEntry1398
  | 8 => fourEntry1399
  | 9 => fourEntry1400
  | 10 => fourEntry1401
  | 11 => fourEntry1402
  | 12 => fourEntry1403
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1392_representative_ok :
    fourEntry1392.ok (fourStrip2_71.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1393_representative_ok :
    fourEntry1393.ok (fourStrip2_71.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1395_representative_ok :
    fourEntry1395.ok (fourStrip2_71.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1397_representative_ok :
    fourEntry1397.ok (fourStrip2_71.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1399_representative_ok :
    fourEntry1399.ok (fourStrip2_71.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1401_representative_ok :
    fourEntry1401.ok (fourStrip2_71.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1403_representative_ok :
    fourEntry1403.ok (fourStrip2_71.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_71Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_71Cases h).ok (fourStrip2_71.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1392_representative_ok
  · exact fourEntry1393_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1393
      (c := fourStrip2_71.withThreshold 3) (c' := fourStrip2_71.withThreshold 2) (r := 2) rfl
      fourEntry1393_representative_ok
  · exact fourEntry1395_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1395
      (c := fourStrip2_71.withThreshold 5) (c' := fourStrip2_71.withThreshold 4) (r := 2) rfl
      fourEntry1395_representative_ok
  · exact fourEntry1397_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1397
      (c := fourStrip2_71.withThreshold 7) (c' := fourStrip2_71.withThreshold 6) (r := 2) rfl
      fourEntry1397_representative_ok
  · exact fourEntry1399_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1399
      (c := fourStrip2_71.withThreshold 9) (c' := fourStrip2_71.withThreshold 8) (r := 2) rfl
      fourEntry1399_representative_ok
  · exact fourEntry1401_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1401
      (c := fourStrip2_71.withThreshold 11) (c' := fourStrip2_71.withThreshold 10) (r := 2) rfl
      fourEntry1401_representative_ok
  · exact fourEntry1403_representative_ok

def checkedFourStrip2_71 : CheckedFourStrip := ⟨fourStrip2_71, 2, fourStrip2_71Cases, fourStrip2_71Cases_ok⟩

end Erdos361.Certificates.Row24Signed
