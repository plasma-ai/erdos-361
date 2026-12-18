module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_46 : Cell := ⟨(7483 / 16875), (8983 / 20250), (211233 / 4250000), (1539 / 13600), (-14963071 / 187000000), (3096441 / 7480000), 1⟩

def fourEntry1092 : ClassEvidence := .empty [(1, (532676250 / 520641677)), (2, (81000000 / 30625981)), (6, (40500000 / 30625981)), (7, (40500000 / 30625981)), (10, (40500000 / 30625981))]

def fourEntry1093 : ClassEvidence := .empty [(1, (20250 / 11267)), (6, (20250 / 11267)), (7, (20250 / 11267)), (11, (20250 / 11267))]

def fourEntry1094 : ClassEvidence := fourEntry1093

def fourEntry1095 : ClassEvidence := .empty [(1, (3219486750 / 614961349)), (3, (8910000000 / 1555490471)), (6, (4455000000 / 1555490471)), (7, (4455000000 / 1555490471)), (12, (4455000000 / 1555490471))]

def fourEntry1096 : ClassEvidence := fourEntry1095

def fourEntry1097 : ClassEvidence := .empty [(1, (100570430250 / 5374048007)), (3, (8910000000 / 316120471)), (6, (2227500000 / 316120471)), (7, (2227500000 / 316120471)), (13, (2227500000 / 316120471))]

def fourEntry1098 : ClassEvidence := fourEntry1097

def fourEntry1099 : ClassEvidence := .empty [(0, (72742674375 / 878889766)), (3, (11137500000 / 25849699)), (4, (14850000000 / 25849699)), (5, (2784375000 / 25849699)), (13, (464062500 / 25849699))]

def fourEntry1100 : ClassEvidence := fourEntry1099

def fourEntry1101 : ClassEvidence := .empty [(0, (72742674375 / 878889766)), (3, (11137500000 / 25849699)), (4, (14850000000 / 25849699)), (5, (2784375000 / 25849699)), (13, (464062500 / 25849699))]

def fourEntry1102 : ClassEvidence := fourEntry1101

def fourEntry1103 : ClassEvidence := .empty [(0, (72742674375 / 878889766)), (3, (11137500000 / 25849699)), (4, (14850000000 / 25849699)), (5, (2784375000 / 25849699)), (13, (464062500 / 25849699))]

def fourStrip2_46Cases : ℕ → ClassEvidence
  | 1 => fourEntry1092
  | 2 => fourEntry1093
  | 3 => fourEntry1094
  | 4 => fourEntry1095
  | 5 => fourEntry1096
  | 6 => fourEntry1097
  | 7 => fourEntry1098
  | 8 => fourEntry1099
  | 9 => fourEntry1100
  | 10 => fourEntry1101
  | 11 => fourEntry1102
  | 12 => fourEntry1103
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1092_representative_ok :
    fourEntry1092.ok (fourStrip2_46.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1093_representative_ok :
    fourEntry1093.ok (fourStrip2_46.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1095_representative_ok :
    fourEntry1095.ok (fourStrip2_46.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1097_representative_ok :
    fourEntry1097.ok (fourStrip2_46.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1099_representative_ok :
    fourEntry1099.ok (fourStrip2_46.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1101_representative_ok :
    fourEntry1101.ok (fourStrip2_46.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1103_representative_ok :
    fourEntry1103.ok (fourStrip2_46.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_46Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_46Cases h).ok (fourStrip2_46.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1092_representative_ok
  · exact fourEntry1093_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1093
      (c := fourStrip2_46.withThreshold 3) (c' := fourStrip2_46.withThreshold 2) (r := 2) rfl
      fourEntry1093_representative_ok
  · exact fourEntry1095_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1095
      (c := fourStrip2_46.withThreshold 5) (c' := fourStrip2_46.withThreshold 4) (r := 2) rfl
      fourEntry1095_representative_ok
  · exact fourEntry1097_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1097
      (c := fourStrip2_46.withThreshold 7) (c' := fourStrip2_46.withThreshold 6) (r := 2) rfl
      fourEntry1097_representative_ok
  · exact fourEntry1099_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1099
      (c := fourStrip2_46.withThreshold 9) (c' := fourStrip2_46.withThreshold 8) (r := 2) rfl
      fourEntry1099_representative_ok
  · exact fourEntry1101_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1101
      (c := fourStrip2_46.withThreshold 11) (c' := fourStrip2_46.withThreshold 10) (r := 2) rfl
      fourEntry1101_representative_ok
  · exact fourEntry1103_representative_ok

def checkedFourStrip2_46 : CheckedFourStrip := ⟨fourStrip2_46, 2, fourStrip2_46Cases, fourStrip2_46Cases_ok⟩

end Erdos361.Certificates.Row24Signed
