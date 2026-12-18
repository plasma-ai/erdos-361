module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_77 : Cell := ⟨(13429 / 30240), (22483 / 50625), (422483 / 8500000), (1539 / 13600), (-3740721 / 46750000), (3096441 / 7480000), 1⟩

def fourEntry1464 : ClassEvidence := .empty [(1, (53267625 / 52037612)), (2, (2025000 / 765259)), (6, (1012500 / 765259)), (7, (1012500 / 765259)), (10, (1012500 / 765259))]

def fourEntry1465 : ClassEvidence := .empty [(1, (50625 / 28142)), (6, (50625 / 28142)), (7, (50625 / 28142)), (11, (50625 / 28142))]

def fourEntry1466 : ClassEvidence := fourEntry1465

def fourEntry1467 : ClassEvidence := .empty [(1, (346094825625 / 65933637097)), (3, (22275000000 / 3878449241)), (6, (11137500000 / 3878449241)), (7, (11137500000 / 3878449241)), (12, (11137500000 / 3878449241))]

def fourEntry1468 : ClassEvidence := fourEntry1467

def fourEntry1469 : ClassEvidence := .empty [(1, (251426075625 / 13308097097)), (3, (22275000000 / 782829241)), (6, (5568750000 / 782829241)), (7, (5568750000 / 782829241)), (13, (5568750000 / 782829241))]

def fourEntry1470 : ClassEvidence := fourEntry1469

def fourEntry1471 : ClassEvidence := .empty [(0, (93110623200 / 1184424923)), (3, (44064000000 / 107674993)), (4, (58752000000 / 107674993)), (5, (11016000000 / 107674993)), (13, (1836000000 / 107674993))]

def fourEntry1472 : ClassEvidence := fourEntry1471

def fourEntry1473 : ClassEvidence := .empty [(0, (93110623200 / 1184424923)), (3, (44064000000 / 107674993)), (4, (58752000000 / 107674993)), (5, (11016000000 / 107674993)), (13, (1836000000 / 107674993))]

def fourEntry1474 : ClassEvidence := fourEntry1473

def fourEntry1475 : ClassEvidence := .empty [(0, (93110623200 / 1184424923)), (3, (44064000000 / 107674993)), (4, (58752000000 / 107674993)), (5, (11016000000 / 107674993)), (13, (1836000000 / 107674993))]

def fourStrip2_77Cases : ℕ → ClassEvidence
  | 1 => fourEntry1464
  | 2 => fourEntry1465
  | 3 => fourEntry1466
  | 4 => fourEntry1467
  | 5 => fourEntry1468
  | 6 => fourEntry1469
  | 7 => fourEntry1470
  | 8 => fourEntry1471
  | 9 => fourEntry1472
  | 10 => fourEntry1473
  | 11 => fourEntry1474
  | 12 => fourEntry1475
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1464_representative_ok :
    fourEntry1464.ok (fourStrip2_77.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1465_representative_ok :
    fourEntry1465.ok (fourStrip2_77.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1467_representative_ok :
    fourEntry1467.ok (fourStrip2_77.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1469_representative_ok :
    fourEntry1469.ok (fourStrip2_77.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1471_representative_ok :
    fourEntry1471.ok (fourStrip2_77.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1473_representative_ok :
    fourEntry1473.ok (fourStrip2_77.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1475_representative_ok :
    fourEntry1475.ok (fourStrip2_77.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_77Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_77Cases h).ok (fourStrip2_77.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1464_representative_ok
  · exact fourEntry1465_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1465
      (c := fourStrip2_77.withThreshold 3) (c' := fourStrip2_77.withThreshold 2) (r := 2) rfl
      fourEntry1465_representative_ok
  · exact fourEntry1467_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1467
      (c := fourStrip2_77.withThreshold 5) (c' := fourStrip2_77.withThreshold 4) (r := 2) rfl
      fourEntry1467_representative_ok
  · exact fourEntry1469_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1469
      (c := fourStrip2_77.withThreshold 7) (c' := fourStrip2_77.withThreshold 6) (r := 2) rfl
      fourEntry1469_representative_ok
  · exact fourEntry1471_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1471
      (c := fourStrip2_77.withThreshold 9) (c' := fourStrip2_77.withThreshold 8) (r := 2) rfl
      fourEntry1471_representative_ok
  · exact fourEntry1473_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1473
      (c := fourStrip2_77.withThreshold 11) (c' := fourStrip2_77.withThreshold 10) (r := 2) rfl
      fourEntry1473_representative_ok
  · exact fourEntry1475_representative_ok

def checkedFourStrip2_77 : CheckedFourStrip := ⟨fourStrip2_77, 2, fourStrip2_77Cases, fourStrip2_77Cases_ok⟩

end Erdos361.Certificates.Row24Signed
