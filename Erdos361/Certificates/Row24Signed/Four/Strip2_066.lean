module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_66 : Cell := ⟨(22466 / 50625), (14983 / 33750), (-30420207 / 374000000), (779679 / 1870000), (-21772199 / 149600000), (2116287 / 3740000), 1⟩

def fourEntry1332 : ClassEvidence := .empty [(1, (20968335000 / 96382662103)), (2, (14850000000 / 5669568359)), (6, (7425000000 / 5669568359)), (7, (7425000000 / 5669568359)), (10, (7425000000 / 5669568359))]

def fourEntry1333 : ClassEvidence := .empty [(1, (33750 / 18767)), (6, (33750 / 18767)), (7, (33750 / 18767)), (11, (33750 / 18767))]

def fourEntry1334 : ClassEvidence := fourEntry1333

def fourEntry1335 : ClassEvidence := .empty [(1, (538148745000 / 87025019141)), (3, (29700000000 / 5119118773)), (6, (14850000000 / 5119118773)), (7, (14850000000 / 5119118773)), (12, (14850000000 / 5119118773))]

def fourEntry1336 : ClassEvidence := fourEntry1335

def fourEntry1337 : ClassEvidence := .empty [(1, (411923745000 / 16836439141)), (3, (29700000000 / 990378773)), (6, (7425000000 / 990378773)), (7, (7425000000 / 990378773)), (13, (7425000000 / 990378773))]

def fourEntry1338 : ClassEvidence := fourEntry1337

def fourEntry1339 : ClassEvidence := .empty [(0, (182711295000 / 2275354817)), (3, (267300000000 / 133844401)), (4, (356400000000 / 133844401)), (5, (66825000000 / 133844401)), (13, (11137500000 / 133844401))]

def fourEntry1340 : ClassEvidence := fourEntry1339

def fourEntry1341 : ClassEvidence := .empty [(0, (182711295000 / 2275354817)), (3, (267300000000 / 133844401)), (4, (356400000000 / 133844401)), (5, (66825000000 / 133844401)), (13, (11137500000 / 133844401))]

def fourEntry1342 : ClassEvidence := fourEntry1341

def fourEntry1343 : ClassEvidence := .empty [(0, (182711295000 / 2275354817)), (3, (267300000000 / 133844401)), (4, (356400000000 / 133844401)), (5, (66825000000 / 133844401)), (13, (11137500000 / 133844401))]

def fourStrip2_66Cases : ℕ → ClassEvidence
  | 1 => fourEntry1332
  | 2 => fourEntry1333
  | 3 => fourEntry1334
  | 4 => fourEntry1335
  | 5 => fourEntry1336
  | 6 => fourEntry1337
  | 7 => fourEntry1338
  | 8 => fourEntry1339
  | 9 => fourEntry1340
  | 10 => fourEntry1341
  | 11 => fourEntry1342
  | 12 => fourEntry1343
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1332_representative_ok :
    fourEntry1332.ok (fourStrip2_66.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1333_representative_ok :
    fourEntry1333.ok (fourStrip2_66.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1335_representative_ok :
    fourEntry1335.ok (fourStrip2_66.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1337_representative_ok :
    fourEntry1337.ok (fourStrip2_66.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1339_representative_ok :
    fourEntry1339.ok (fourStrip2_66.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1341_representative_ok :
    fourEntry1341.ok (fourStrip2_66.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1343_representative_ok :
    fourEntry1343.ok (fourStrip2_66.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_66Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_66Cases h).ok (fourStrip2_66.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1332_representative_ok
  · exact fourEntry1333_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1333
      (c := fourStrip2_66.withThreshold 3) (c' := fourStrip2_66.withThreshold 2) (r := 2) rfl
      fourEntry1333_representative_ok
  · exact fourEntry1335_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1335
      (c := fourStrip2_66.withThreshold 5) (c' := fourStrip2_66.withThreshold 4) (r := 2) rfl
      fourEntry1335_representative_ok
  · exact fourEntry1337_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1337
      (c := fourStrip2_66.withThreshold 7) (c' := fourStrip2_66.withThreshold 6) (r := 2) rfl
      fourEntry1337_representative_ok
  · exact fourEntry1339_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1339
      (c := fourStrip2_66.withThreshold 9) (c' := fourStrip2_66.withThreshold 8) (r := 2) rfl
      fourEntry1339_representative_ok
  · exact fourEntry1341_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1341
      (c := fourStrip2_66.withThreshold 11) (c' := fourStrip2_66.withThreshold 10) (r := 2) rfl
      fourEntry1341_representative_ok
  · exact fourEntry1343_representative_ok

def checkedFourStrip2_66 : CheckedFourStrip := ⟨fourStrip2_66, 2, fourStrip2_66Cases, fourStrip2_66Cases_ok⟩

end Erdos361.Certificates.Row24Signed
