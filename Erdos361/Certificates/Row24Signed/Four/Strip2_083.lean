module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_83 : Cell := ⟨(22483 / 50625), (44983 / 101250), (-15210197 / 187000000), (779679 / 1870000), (-54430591 / 374000000), (2116287 / 3740000), 1⟩

def fourEntry1536 : ClassEvidence := .empty [(1, (31452502500 / 144563241989)), (2, (22275000000 / 8503720117)), (6, (11137500000 / 8503720117)), (7, (11137500000 / 8503720117)), (10, (11137500000 / 8503720117))]

def fourEntry1537 : ClassEvidence := .empty [(1, (101250 / 56267)), (6, (101250 / 56267)), (7, (101250 / 56267)), (11, (101250 / 56267))]

def fourEntry1538 : ClassEvidence := fourEntry1537

def fourEntry1539 : ClassEvidence := .empty [(1, (807223117500 / 130266650533)), (3, (44550000000 / 7662744149)), (6, (22275000000 / 7662744149)), (7, (22275000000 / 7662744149)), (12, (22275000000 / 7662744149))]

def fourEntry1540 : ClassEvidence := fourEntry1539

def fourEntry1541 : ClassEvidence := .empty [(1, (617885617500 / 25047360533)), (3, (44550000000 / 1473374149)), (6, (11137500000 / 1473374149)), (7, (11137500000 / 1473374149)), (13, (11137500000 / 1473374149))]

def fourEntry1542 : ClassEvidence := fourEntry1541

def fourEntry1543 : ClassEvidence := .empty [(0, (91355647500 / 1168922873)), (3, (133650000000 / 68760169)), (4, (178200000000 / 68760169)), (5, (33412500000 / 68760169)), (13, (5568750000 / 68760169))]

def fourEntry1544 : ClassEvidence := fourEntry1543

def fourEntry1545 : ClassEvidence := .empty [(0, (91355647500 / 1168922873)), (3, (133650000000 / 68760169)), (4, (178200000000 / 68760169)), (5, (33412500000 / 68760169)), (13, (5568750000 / 68760169))]

def fourEntry1546 : ClassEvidence := fourEntry1545

def fourEntry1547 : ClassEvidence := .empty [(0, (91355647500 / 1168922873)), (3, (133650000000 / 68760169)), (4, (178200000000 / 68760169)), (5, (33412500000 / 68760169)), (13, (5568750000 / 68760169))]

def fourStrip2_83Cases : ℕ → ClassEvidence
  | 1 => fourEntry1536
  | 2 => fourEntry1537
  | 3 => fourEntry1538
  | 4 => fourEntry1539
  | 5 => fourEntry1540
  | 6 => fourEntry1541
  | 7 => fourEntry1542
  | 8 => fourEntry1543
  | 9 => fourEntry1544
  | 10 => fourEntry1545
  | 11 => fourEntry1546
  | 12 => fourEntry1547
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1536_representative_ok :
    fourEntry1536.ok (fourStrip2_83.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1537_representative_ok :
    fourEntry1537.ok (fourStrip2_83.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1539_representative_ok :
    fourEntry1539.ok (fourStrip2_83.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1541_representative_ok :
    fourEntry1541.ok (fourStrip2_83.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1543_representative_ok :
    fourEntry1543.ok (fourStrip2_83.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1545_representative_ok :
    fourEntry1545.ok (fourStrip2_83.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1547_representative_ok :
    fourEntry1547.ok (fourStrip2_83.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_83Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_83Cases h).ok (fourStrip2_83.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1536_representative_ok
  · exact fourEntry1537_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1537
      (c := fourStrip2_83.withThreshold 3) (c' := fourStrip2_83.withThreshold 2) (r := 2) rfl
      fourEntry1537_representative_ok
  · exact fourEntry1539_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1539
      (c := fourStrip2_83.withThreshold 5) (c' := fourStrip2_83.withThreshold 4) (r := 2) rfl
      fourEntry1539_representative_ok
  · exact fourEntry1541_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1541
      (c := fourStrip2_83.withThreshold 7) (c' := fourStrip2_83.withThreshold 6) (r := 2) rfl
      fourEntry1541_representative_ok
  · exact fourEntry1543_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1543
      (c := fourStrip2_83.withThreshold 9) (c' := fourStrip2_83.withThreshold 8) (r := 2) rfl
      fourEntry1543_representative_ok
  · exact fourEntry1545_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1545
      (c := fourStrip2_83.withThreshold 11) (c' := fourStrip2_83.withThreshold 10) (r := 2) rfl
      fourEntry1545_representative_ok
  · exact fourEntry1547_representative_ok

def checkedFourStrip2_83 : CheckedFourStrip := ⟨fourStrip2_83, 2, fourStrip2_83Cases, fourStrip2_83Cases_ok⟩

end Erdos361.Certificates.Row24Signed
