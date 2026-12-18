module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_42 : Cell := ⟨(4469 / 10080), (7483 / 16875), (-1521001 / 18700000), (779679 / 1870000), (-13607601 / 93500000), (2116287 / 3740000), 1⟩

def fourEntry1044 : ClassEvidence := .empty [(1, (5242083750 / 24098337539)), (2, (3712500000 / 1417549267)), (6, (1856250000 / 1417549267)), (7, (1856250000 / 1417549267)), (10, (1856250000 / 1417549267))]

def fourEntry1045 : ClassEvidence := .empty [(1, (16875 / 9392)), (6, (16875 / 9392)), (7, (16875 / 9392)), (11, (16875 / 9392))]

def fourEntry1046 : ClassEvidence := fourEntry1045

def fourEntry1047 : ClassEvidence := .empty [(1, (67268593125 / 10911995054)), (3, (1856250000 / 320941031)), (6, (928125000 / 320941031)), (7, (928125000 / 320941031)), (12, (928125000 / 320941031))]

def fourEntry1048 : ClassEvidence := fourEntry1047

def fourEntry1049 : ClassEvidence := .empty [(1, (51490468125 / 2130475054)), (3, (1856250000 / 62661031)), (6, (464062500 / 62661031)), (7, (464062500 / 62661031)), (13, (464062500 / 62661031))]

def fourEntry1050 : ClassEvidence := fourEntry1049

def fourEntry1051 : ClassEvidence := .empty [(0, (22737405600 / 273471803)), (3, (51408000000 / 24861073)), (4, (68544000000 / 24861073)), (5, (12852000000 / 24861073)), (13, (2142000000 / 24861073))]

def fourEntry1052 : ClassEvidence := fourEntry1051

def fourEntry1053 : ClassEvidence := .empty [(0, (22737405600 / 273471803)), (3, (51408000000 / 24861073)), (4, (68544000000 / 24861073)), (5, (12852000000 / 24861073)), (13, (2142000000 / 24861073))]

def fourEntry1054 : ClassEvidence := fourEntry1053

def fourEntry1055 : ClassEvidence := .empty [(0, (22737405600 / 273471803)), (3, (51408000000 / 24861073)), (4, (68544000000 / 24861073)), (5, (12852000000 / 24861073)), (13, (2142000000 / 24861073))]

def fourStrip2_42Cases : ℕ → ClassEvidence
  | 1 => fourEntry1044
  | 2 => fourEntry1045
  | 3 => fourEntry1046
  | 4 => fourEntry1047
  | 5 => fourEntry1048
  | 6 => fourEntry1049
  | 7 => fourEntry1050
  | 8 => fourEntry1051
  | 9 => fourEntry1052
  | 10 => fourEntry1053
  | 11 => fourEntry1054
  | 12 => fourEntry1055
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1044_representative_ok :
    fourEntry1044.ok (fourStrip2_42.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1045_representative_ok :
    fourEntry1045.ok (fourStrip2_42.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1047_representative_ok :
    fourEntry1047.ok (fourStrip2_42.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1049_representative_ok :
    fourEntry1049.ok (fourStrip2_42.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1051_representative_ok :
    fourEntry1051.ok (fourStrip2_42.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1053_representative_ok :
    fourEntry1053.ok (fourStrip2_42.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1055_representative_ok :
    fourEntry1055.ok (fourStrip2_42.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_42Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_42Cases h).ok (fourStrip2_42.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1044_representative_ok
  · exact fourEntry1045_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1045
      (c := fourStrip2_42.withThreshold 3) (c' := fourStrip2_42.withThreshold 2) (r := 2) rfl
      fourEntry1045_representative_ok
  · exact fourEntry1047_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1047
      (c := fourStrip2_42.withThreshold 5) (c' := fourStrip2_42.withThreshold 4) (r := 2) rfl
      fourEntry1047_representative_ok
  · exact fourEntry1049_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1049
      (c := fourStrip2_42.withThreshold 7) (c' := fourStrip2_42.withThreshold 6) (r := 2) rfl
      fourEntry1049_representative_ok
  · exact fourEntry1051_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1051
      (c := fourStrip2_42.withThreshold 9) (c' := fourStrip2_42.withThreshold 8) (r := 2) rfl
      fourEntry1051_representative_ok
  · exact fourEntry1053_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1053
      (c := fourStrip2_42.withThreshold 11) (c' := fourStrip2_42.withThreshold 10) (r := 2) rfl
      fourEntry1053_representative_ok
  · exact fourEntry1055_representative_ok

def checkedFourStrip2_42 : CheckedFourStrip := ⟨fourStrip2_42, 2, fourStrip2_42Cases, fourStrip2_42Cases_ok⟩

end Erdos361.Certificates.Row24Signed
