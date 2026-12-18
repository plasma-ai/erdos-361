module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_88 : Cell := ⟨(44983 / 101250), (4 / 9), (-15210197 / 187000000), (779679 / 1870000), (-54430591 / 374000000), (2116287 / 3740000), 1⟩

def fourEntry1596 : ClassEvidence := .empty [(1, (139788900 / 642479827)), (2, (9000000 / 3435721)), (6, (4500000 / 3435721)), (7, (4500000 / 3435721)), (10, (4500000 / 3435721))]

def fourEntry1597 : ClassEvidence := .empty [(1, (9 / 5)), (6, (9 / 5)), (7, (9 / 5)), (11, (9 / 5))]

def fourEntry1598 : ClassEvidence := fourEntry1597

def fourEntry1599 : ClassEvidence := .empty [(1, (3587658300 / 578360519)), (3, (18000000 / 3092837)), (6, (9000000 / 3092837)), (7, (9000000 / 3092837)), (12, (9000000 / 3092837))]

def fourEntry1600 : ClassEvidence := fourEntry1599

def fourEntry1601 : ClassEvidence := .empty [(1, (2746158300 / 110860519)), (3, (18000000 / 592837)), (6, (4500000 / 592837)), (7, (4500000 / 592837)), (13, (4500000 / 592837))]

def fourEntry1602 : ClassEvidence := fourEntry1601

def fourEntry1603 : ClassEvidence := .empty [(0, (91355647500 / 1184261599)), (3, (133650000000 / 69662447)), (4, (178200000000 / 69662447)), (5, (33412500000 / 69662447)), (13, (5568750000 / 69662447))]

def fourEntry1604 : ClassEvidence := fourEntry1603

def fourEntry1605 : ClassEvidence := .empty [(0, (91355647500 / 1184261599)), (3, (133650000000 / 69662447)), (4, (178200000000 / 69662447)), (5, (33412500000 / 69662447)), (13, (5568750000 / 69662447))]

def fourEntry1606 : ClassEvidence := fourEntry1605

def fourEntry1607 : ClassEvidence := .empty [(0, (91355647500 / 1184261599)), (3, (133650000000 / 69662447)), (4, (178200000000 / 69662447)), (5, (33412500000 / 69662447)), (13, (5568750000 / 69662447))]

def fourStrip2_88Cases : ℕ → ClassEvidence
  | 1 => fourEntry1596
  | 2 => fourEntry1597
  | 3 => fourEntry1598
  | 4 => fourEntry1599
  | 5 => fourEntry1600
  | 6 => fourEntry1601
  | 7 => fourEntry1602
  | 8 => fourEntry1603
  | 9 => fourEntry1604
  | 10 => fourEntry1605
  | 11 => fourEntry1606
  | 12 => fourEntry1607
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1596_representative_ok :
    fourEntry1596.ok (fourStrip2_88.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1597_representative_ok :
    fourEntry1597.ok (fourStrip2_88.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1599_representative_ok :
    fourEntry1599.ok (fourStrip2_88.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1601_representative_ok :
    fourEntry1601.ok (fourStrip2_88.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1603_representative_ok :
    fourEntry1603.ok (fourStrip2_88.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1605_representative_ok :
    fourEntry1605.ok (fourStrip2_88.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1607_representative_ok :
    fourEntry1607.ok (fourStrip2_88.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_88Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_88Cases h).ok (fourStrip2_88.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1596_representative_ok
  · exact fourEntry1597_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1597
      (c := fourStrip2_88.withThreshold 3) (c' := fourStrip2_88.withThreshold 2) (r := 2) rfl
      fourEntry1597_representative_ok
  · exact fourEntry1599_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1599
      (c := fourStrip2_88.withThreshold 5) (c' := fourStrip2_88.withThreshold 4) (r := 2) rfl
      fourEntry1599_representative_ok
  · exact fourEntry1601_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1601
      (c := fourStrip2_88.withThreshold 7) (c' := fourStrip2_88.withThreshold 6) (r := 2) rfl
      fourEntry1601_representative_ok
  · exact fourEntry1603_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1603
      (c := fourStrip2_88.withThreshold 9) (c' := fourStrip2_88.withThreshold 8) (r := 2) rfl
      fourEntry1603_representative_ok
  · exact fourEntry1605_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1605
      (c := fourStrip2_88.withThreshold 11) (c' := fourStrip2_88.withThreshold 10) (r := 2) rfl
      fourEntry1605_representative_ok
  · exact fourEntry1607_representative_ok

def checkedFourStrip2_88 : CheckedFourStrip := ⟨fourStrip2_88, 2, fourStrip2_88Cases, fourStrip2_88Cases_ok⟩

end Erdos361.Certificates.Row24Signed
