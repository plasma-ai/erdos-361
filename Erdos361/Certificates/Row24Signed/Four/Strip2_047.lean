module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_47 : Cell := ⟨(7483 / 16875), (8983 / 20250), (-14963071 / 187000000), (3096441 / 7480000), (-10836693 / 74800000), (8442873 / 14960000), 1⟩

def fourEntry1104 : ClassEvidence := .empty [(1, (13032069750 / 57833821993)), (2, (8910000000 / 3401989529)), (6, (4455000000 / 3401989529)), (7, (4455000000 / 3401989529)), (10, (4455000000 / 3401989529))]

def fourEntry1105 : ClassEvidence := .empty [(1, (20250 / 11267)), (6, (20250 / 11267)), (7, (20250 / 11267)), (11, (20250 / 11267))]

def fourEntry1106 : ClassEvidence := fourEntry1105

def fourEntry1107 : ClassEvidence := .empty [(1, (322438178250 / 52323438491)), (3, (17820000000 / 3077849323)), (6, (8910000000 / 3077849323)), (7, (8910000000 / 3077849323)), (12, (8910000000 / 3077849323))]

def fourEntry1108 : ClassEvidence := fourEntry1107

def fourEntry1109 : ClassEvidence := .empty [(1, (246703178250 / 10184858491)), (3, (17820000000 / 599109323)), (6, (4455000000 / 599109323)), (7, (4455000000 / 599109323)), (13, (4455000000 / 599109323))]

def fourEntry1110 : ClassEvidence := fourEntry1109

def fourEntry1111 : ClassEvidence := .empty [(0, (31579554375 / 368810648)), (3, (5568750000 / 2711843)), (4, (7425000000 / 2711843)), (5, (1392187500 / 2711843)), (13, (232031250 / 2711843))]

def fourEntry1112 : ClassEvidence := fourEntry1111

def fourEntry1113 : ClassEvidence := .empty [(0, (31579554375 / 368810648)), (3, (5568750000 / 2711843)), (4, (7425000000 / 2711843)), (5, (1392187500 / 2711843)), (13, (232031250 / 2711843))]

def fourEntry1114 : ClassEvidence := fourEntry1113

def fourEntry1115 : ClassEvidence := .empty [(0, (31579554375 / 368810648)), (3, (5568750000 / 2711843)), (4, (7425000000 / 2711843)), (5, (1392187500 / 2711843)), (13, (232031250 / 2711843))]

def fourStrip2_47Cases : ℕ → ClassEvidence
  | 1 => fourEntry1104
  | 2 => fourEntry1105
  | 3 => fourEntry1106
  | 4 => fourEntry1107
  | 5 => fourEntry1108
  | 6 => fourEntry1109
  | 7 => fourEntry1110
  | 8 => fourEntry1111
  | 9 => fourEntry1112
  | 10 => fourEntry1113
  | 11 => fourEntry1114
  | 12 => fourEntry1115
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1104_representative_ok :
    fourEntry1104.ok (fourStrip2_47.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1105_representative_ok :
    fourEntry1105.ok (fourStrip2_47.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1107_representative_ok :
    fourEntry1107.ok (fourStrip2_47.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1109_representative_ok :
    fourEntry1109.ok (fourStrip2_47.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1111_representative_ok :
    fourEntry1111.ok (fourStrip2_47.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1113_representative_ok :
    fourEntry1113.ok (fourStrip2_47.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1115_representative_ok :
    fourEntry1115.ok (fourStrip2_47.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_47Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_47Cases h).ok (fourStrip2_47.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1104_representative_ok
  · exact fourEntry1105_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1105
      (c := fourStrip2_47.withThreshold 3) (c' := fourStrip2_47.withThreshold 2) (r := 2) rfl
      fourEntry1105_representative_ok
  · exact fourEntry1107_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1107
      (c := fourStrip2_47.withThreshold 5) (c' := fourStrip2_47.withThreshold 4) (r := 2) rfl
      fourEntry1107_representative_ok
  · exact fourEntry1109_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1109
      (c := fourStrip2_47.withThreshold 7) (c' := fourStrip2_47.withThreshold 6) (r := 2) rfl
      fourEntry1109_representative_ok
  · exact fourEntry1111_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1111
      (c := fourStrip2_47.withThreshold 9) (c' := fourStrip2_47.withThreshold 8) (r := 2) rfl
      fourEntry1111_representative_ok
  · exact fourEntry1113_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1113
      (c := fourStrip2_47.withThreshold 11) (c' := fourStrip2_47.withThreshold 10) (r := 2) rfl
      fourEntry1113_representative_ok
  · exact fourEntry1115_representative_ok

def checkedFourStrip2_47 : CheckedFourStrip := ⟨fourStrip2_47, 2, fourStrip2_47Cases, fourStrip2_47Cases_ok⟩

end Erdos361.Certificates.Row24Signed
