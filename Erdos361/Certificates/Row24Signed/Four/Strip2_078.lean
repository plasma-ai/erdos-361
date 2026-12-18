module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_78 : Cell := ⟨(13429 / 30240), (22483 / 50625), (-3740721 / 46750000), (3096441 / 7480000), (-27091639 / 187000000), (8442873 / 14960000), 1⟩

def fourEntry1476 : ClassEvidence := .empty [(1, (4654310625 / 20652646129)), (2, (22275000000 / 8504030759)), (6, (11137500000 / 8504030759)), (7, (11137500000 / 8504030759)), (10, (11137500000 / 8504030759))]

def fourEntry1477 : ClassEvidence := .empty [(1, (50625 / 28142)), (6, (50625 / 28142)), (7, (50625 / 28142)), (11, (50625 / 28142))]

def fourEntry1478 : ClassEvidence := fourEntry1477

def fourEntry1479 : ClassEvidence := .empty [(1, (806095445625 / 130402184291)), (3, (44550000000 / 7670716723)), (6, (22275000000 / 7670716723)), (7, (22275000000 / 7670716723)), (12, (22275000000 / 7670716723))]

def fourEntry1480 : ClassEvidence := fourEntry1479

def fourEntry1481 : ClassEvidence := .empty [(1, (616757945625 / 25151104291)), (3, (44550000000 / 1479476723)), (6, (11137500000 / 1479476723)), (7, (11137500000 / 1479476723)), (13, (11137500000 / 1479476723))]

def fourEntry1482 : ClassEvidence := fourEntry1481

def fourEntry1483 : ClassEvidence := .empty [(0, (282952807200 / 3483273277)), (3, (616896000000 / 316661207)), (4, (822528000000 / 316661207)), (5, (154224000000 / 316661207)), (13, (25704000000 / 316661207))]

def fourEntry1484 : ClassEvidence := fourEntry1483

def fourEntry1485 : ClassEvidence := .empty [(0, (282952807200 / 3483273277)), (3, (616896000000 / 316661207)), (4, (822528000000 / 316661207)), (5, (154224000000 / 316661207)), (13, (25704000000 / 316661207))]

def fourEntry1486 : ClassEvidence := fourEntry1485

def fourEntry1487 : ClassEvidence := .empty [(0, (282952807200 / 3483273277)), (3, (616896000000 / 316661207)), (4, (822528000000 / 316661207)), (5, (154224000000 / 316661207)), (13, (25704000000 / 316661207))]

def fourStrip2_78Cases : ℕ → ClassEvidence
  | 1 => fourEntry1476
  | 2 => fourEntry1477
  | 3 => fourEntry1478
  | 4 => fourEntry1479
  | 5 => fourEntry1480
  | 6 => fourEntry1481
  | 7 => fourEntry1482
  | 8 => fourEntry1483
  | 9 => fourEntry1484
  | 10 => fourEntry1485
  | 11 => fourEntry1486
  | 12 => fourEntry1487
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1476_representative_ok :
    fourEntry1476.ok (fourStrip2_78.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1477_representative_ok :
    fourEntry1477.ok (fourStrip2_78.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1479_representative_ok :
    fourEntry1479.ok (fourStrip2_78.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1481_representative_ok :
    fourEntry1481.ok (fourStrip2_78.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1483_representative_ok :
    fourEntry1483.ok (fourStrip2_78.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1485_representative_ok :
    fourEntry1485.ok (fourStrip2_78.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1487_representative_ok :
    fourEntry1487.ok (fourStrip2_78.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_78Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_78Cases h).ok (fourStrip2_78.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1476_representative_ok
  · exact fourEntry1477_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1477
      (c := fourStrip2_78.withThreshold 3) (c' := fourStrip2_78.withThreshold 2) (r := 2) rfl
      fourEntry1477_representative_ok
  · exact fourEntry1479_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1479
      (c := fourStrip2_78.withThreshold 5) (c' := fourStrip2_78.withThreshold 4) (r := 2) rfl
      fourEntry1479_representative_ok
  · exact fourEntry1481_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1481
      (c := fourStrip2_78.withThreshold 7) (c' := fourStrip2_78.withThreshold 6) (r := 2) rfl
      fourEntry1481_representative_ok
  · exact fourEntry1483_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1483
      (c := fourStrip2_78.withThreshold 9) (c' := fourStrip2_78.withThreshold 8) (r := 2) rfl
      fourEntry1483_representative_ok
  · exact fourEntry1485_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1485
      (c := fourStrip2_78.withThreshold 11) (c' := fourStrip2_78.withThreshold 10) (r := 2) rfl
      fourEntry1485_representative_ok
  · exact fourEntry1487_representative_ok

def checkedFourStrip2_78 : CheckedFourStrip := ⟨fourStrip2_78, 2, fourStrip2_78Cases, fourStrip2_78Cases_ok⟩

end Erdos361.Certificates.Row24Signed
