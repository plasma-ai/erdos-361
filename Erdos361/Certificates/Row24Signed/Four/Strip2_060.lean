module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_60 : Cell := ⟨(6709 / 15120), (22466 / 50625), (-30420207 / 374000000), (779679 / 1870000), (-21772199 / 149600000), (2116287 / 3740000), 1⟩

def fourEntry1260 : ClassEvidence := .empty [(1, (62905005000 / 289158548137)), (2, (44550000000 / 17009326361)), (6, (22275000000 / 17009326361)), (7, (22275000000 / 17009326361)), (10, (22275000000 / 17009326361))]

def fourEntry1261 : ClassEvidence := .empty [(1, (50625 / 28159)), (6, (50625 / 28159)), (7, (50625 / 28159)), (11, (50625 / 28159))]

def fourEntry1262 : ClassEvidence := fourEntry1261

def fourEntry1263 : ClassEvidence := .empty [(1, (1614446235000 / 261346124939)), (3, (89100000000 / 15373301467)), (6, (44550000000 / 15373301467)), (7, (44550000000 / 15373301467)), (12, (44550000000 / 15373301467))]

def fourEntry1264 : ClassEvidence := fourEntry1263

def fourEntry1265 : ClassEvidence := .empty [(1, (1235771235000 / 50716804939)), (3, (89100000000 / 2983341467)), (6, (22275000000 / 2983341467)), (7, (22275000000 / 2983341467)), (13, (22275000000 / 2983341467))]

def fourEntry1266 : ClassEvidence := fourEntry1265

def fourEntry1267 : ClassEvidence := .empty [(0, (6821221680 / 84565217)), (3, (15422400000 / 7687747)), (4, (20563200000 / 7687747)), (5, (3855600000 / 7687747)), (13, (642600000 / 7687747))]

def fourEntry1268 : ClassEvidence := fourEntry1267

def fourEntry1269 : ClassEvidence := .empty [(0, (6821221680 / 84565217)), (3, (15422400000 / 7687747)), (4, (20563200000 / 7687747)), (5, (3855600000 / 7687747)), (13, (642600000 / 7687747))]

def fourEntry1270 : ClassEvidence := fourEntry1269

def fourEntry1271 : ClassEvidence := .empty [(0, (6821221680 / 84565217)), (3, (15422400000 / 7687747)), (4, (20563200000 / 7687747)), (5, (3855600000 / 7687747)), (13, (642600000 / 7687747))]

def fourStrip2_60Cases : ℕ → ClassEvidence
  | 1 => fourEntry1260
  | 2 => fourEntry1261
  | 3 => fourEntry1262
  | 4 => fourEntry1263
  | 5 => fourEntry1264
  | 6 => fourEntry1265
  | 7 => fourEntry1266
  | 8 => fourEntry1267
  | 9 => fourEntry1268
  | 10 => fourEntry1269
  | 11 => fourEntry1270
  | 12 => fourEntry1271
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1260_representative_ok :
    fourEntry1260.ok (fourStrip2_60.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1261_representative_ok :
    fourEntry1261.ok (fourStrip2_60.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1263_representative_ok :
    fourEntry1263.ok (fourStrip2_60.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1265_representative_ok :
    fourEntry1265.ok (fourStrip2_60.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1267_representative_ok :
    fourEntry1267.ok (fourStrip2_60.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1269_representative_ok :
    fourEntry1269.ok (fourStrip2_60.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1271_representative_ok :
    fourEntry1271.ok (fourStrip2_60.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_60Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_60Cases h).ok (fourStrip2_60.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1260_representative_ok
  · exact fourEntry1261_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1261
      (c := fourStrip2_60.withThreshold 3) (c' := fourStrip2_60.withThreshold 2) (r := 2) rfl
      fourEntry1261_representative_ok
  · exact fourEntry1263_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1263
      (c := fourStrip2_60.withThreshold 5) (c' := fourStrip2_60.withThreshold 4) (r := 2) rfl
      fourEntry1263_representative_ok
  · exact fourEntry1265_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1265
      (c := fourStrip2_60.withThreshold 7) (c' := fourStrip2_60.withThreshold 6) (r := 2) rfl
      fourEntry1265_representative_ok
  · exact fourEntry1267_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1267
      (c := fourStrip2_60.withThreshold 9) (c' := fourStrip2_60.withThreshold 8) (r := 2) rfl
      fourEntry1267_representative_ok
  · exact fourEntry1269_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1269
      (c := fourStrip2_60.withThreshold 11) (c' := fourStrip2_60.withThreshold 10) (r := 2) rfl
      fourEntry1269_representative_ok
  · exact fourEntry1271_representative_ok

def checkedFourStrip2_60 : CheckedFourStrip := ⟨fourStrip2_60, 2, fourStrip2_60Cases, fourStrip2_60Cases_ok⟩

end Erdos361.Certificates.Row24Signed
