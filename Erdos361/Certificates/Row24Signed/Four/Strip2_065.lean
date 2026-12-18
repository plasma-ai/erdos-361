module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_65 : Cell := ⟨(22466 / 50625), (14983 / 33750), (800017 / 17000000), (81 / 680), (-30420207 / 374000000), (779679 / 1870000), 1⟩

def fourEntry1320 : ClassEvidence := .empty [(1, (174825000 / 173488519)), (2, (27000000 / 10205207)), (6, (13500000 / 10205207)), (7, (13500000 / 10205207)), (10, (13500000 / 10205207))]

def fourEntry1321 : ClassEvidence := .empty [(1, (33750 / 18767)), (6, (33750 / 18767)), (7, (33750 / 18767)), (11, (33750 / 18767))]

def fourEntry1322 : ClassEvidence := fourEntry1321

def fourEntry1323 : ClassEvidence := .empty [(1, (231481665000 / 43994497897)), (3, (14850000000 / 2587911641)), (6, (7425000000 / 2587911641)), (7, (7425000000 / 2587911641)), (12, (7425000000 / 2587911641))]

def fourEntry1324 : ClassEvidence := fourEntry1323

def fourEntry1325 : ClassEvidence := .empty [(1, (168369165000 / 8900207897)), (3, (14850000000 / 523541641)), (6, (3712500000 / 523541641)), (7, (3712500000 / 523541641)), (13, (3712500000 / 523541641))]

def fourEntry1326 : ClassEvidence := fourEntry1325

def fourEntry1327 : ClassEvidence := .empty [(0, (429690015000 / 5418765589)), (3, (133650000000 / 318750917)), (4, (178200000000 / 318750917)), (5, (33412500000 / 318750917)), (13, (5568750000 / 318750917))]

def fourEntry1328 : ClassEvidence := fourEntry1327

def fourEntry1329 : ClassEvidence := .empty [(0, (429690015000 / 5418765589)), (3, (133650000000 / 318750917)), (4, (178200000000 / 318750917)), (5, (33412500000 / 318750917)), (13, (5568750000 / 318750917))]

def fourEntry1330 : ClassEvidence := fourEntry1329

def fourEntry1331 : ClassEvidence := .empty [(0, (429690015000 / 5418765589)), (3, (133650000000 / 318750917)), (4, (178200000000 / 318750917)), (5, (33412500000 / 318750917)), (13, (5568750000 / 318750917))]

def fourStrip2_65Cases : ℕ → ClassEvidence
  | 1 => fourEntry1320
  | 2 => fourEntry1321
  | 3 => fourEntry1322
  | 4 => fourEntry1323
  | 5 => fourEntry1324
  | 6 => fourEntry1325
  | 7 => fourEntry1326
  | 8 => fourEntry1327
  | 9 => fourEntry1328
  | 10 => fourEntry1329
  | 11 => fourEntry1330
  | 12 => fourEntry1331
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1320_representative_ok :
    fourEntry1320.ok (fourStrip2_65.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1321_representative_ok :
    fourEntry1321.ok (fourStrip2_65.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1323_representative_ok :
    fourEntry1323.ok (fourStrip2_65.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1325_representative_ok :
    fourEntry1325.ok (fourStrip2_65.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1327_representative_ok :
    fourEntry1327.ok (fourStrip2_65.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1329_representative_ok :
    fourEntry1329.ok (fourStrip2_65.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1331_representative_ok :
    fourEntry1331.ok (fourStrip2_65.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_65Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_65Cases h).ok (fourStrip2_65.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1320_representative_ok
  · exact fourEntry1321_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1321
      (c := fourStrip2_65.withThreshold 3) (c' := fourStrip2_65.withThreshold 2) (r := 2) rfl
      fourEntry1321_representative_ok
  · exact fourEntry1323_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1323
      (c := fourStrip2_65.withThreshold 5) (c' := fourStrip2_65.withThreshold 4) (r := 2) rfl
      fourEntry1323_representative_ok
  · exact fourEntry1325_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1325
      (c := fourStrip2_65.withThreshold 7) (c' := fourStrip2_65.withThreshold 6) (r := 2) rfl
      fourEntry1325_representative_ok
  · exact fourEntry1327_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1327
      (c := fourStrip2_65.withThreshold 9) (c' := fourStrip2_65.withThreshold 8) (r := 2) rfl
      fourEntry1327_representative_ok
  · exact fourEntry1329_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1329
      (c := fourStrip2_65.withThreshold 11) (c' := fourStrip2_65.withThreshold 10) (r := 2) rfl
      fourEntry1329_representative_ok
  · exact fourEntry1331_representative_ok

def checkedFourStrip2_65 : CheckedFourStrip := ⟨fourStrip2_65, 2, fourStrip2_65Cases, fourStrip2_65Cases_ok⟩

end Erdos361.Certificates.Row24Signed
