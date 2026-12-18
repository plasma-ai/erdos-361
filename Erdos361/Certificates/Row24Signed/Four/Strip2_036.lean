module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_36 : Cell := ⟨(22432 / 50625), (3829 / 8640), (-29926329 / 374000000), (3096441 / 7480000), (-108367117 / 748000000), (8442873 / 14960000), 1⟩

def fourEntry972 : ClassEvidence := .empty [(1, (27801748800 / 123390714689)), (2, (29376000000 / 11217337699)), (6, (14688000000 / 11217337699)), (7, (14688000000 / 11217337699)), (10, (14688000000 / 11217337699))]

def fourEntry973 : ClassEvidence := .empty [(1, (8640 / 4811)), (6, (8640 / 4811)), (7, (8640 / 4811)), (11, (8640 / 4811))]

def fourEntry974 : ClassEvidence := fourEntry973

def fourEntry975 : ClassEvidence := .empty [(1, (687868113600 / 111921785503)), (3, (58752000000 / 10174707773)), (6, (29376000000 / 10174707773)), (7, (29376000000 / 10174707773)), (12, (29376000000 / 10174707773))]

def fourEntry976 : ClassEvidence := fourEntry975

def fourEntry977 : ClassEvidence := .empty [(1, (526300113600 / 21956085503)), (3, (58752000000 / 1996007773)), (6, (14688000000 / 1996007773)), (7, (14688000000 / 1996007773)), (13, (14688000000 / 1996007773))]

def fourEntry978 : ClassEvidence := fourEntry977

def fourEntry979 : ClassEvidence := .empty [(0, (189477326250 / 2150372959)), (3, (267300000000 / 126492527)), (4, (356400000000 / 126492527)), (5, (66825000000 / 126492527)), (13, (11137500000 / 126492527))]

def fourEntry980 : ClassEvidence := fourEntry979

def fourEntry981 : ClassEvidence := .empty [(0, (189477326250 / 2150372959)), (3, (267300000000 / 126492527)), (4, (356400000000 / 126492527)), (5, (66825000000 / 126492527)), (13, (11137500000 / 126492527))]

def fourEntry982 : ClassEvidence := fourEntry981

def fourEntry983 : ClassEvidence := .empty [(0, (189477326250 / 2150372959)), (3, (267300000000 / 126492527)), (4, (356400000000 / 126492527)), (5, (66825000000 / 126492527)), (13, (11137500000 / 126492527))]

def fourStrip2_36Cases : ℕ → ClassEvidence
  | 1 => fourEntry972
  | 2 => fourEntry973
  | 3 => fourEntry974
  | 4 => fourEntry975
  | 5 => fourEntry976
  | 6 => fourEntry977
  | 7 => fourEntry978
  | 8 => fourEntry979
  | 9 => fourEntry980
  | 10 => fourEntry981
  | 11 => fourEntry982
  | 12 => fourEntry983
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry972_representative_ok :
    fourEntry972.ok (fourStrip2_36.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry973_representative_ok :
    fourEntry973.ok (fourStrip2_36.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry975_representative_ok :
    fourEntry975.ok (fourStrip2_36.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry977_representative_ok :
    fourEntry977.ok (fourStrip2_36.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry979_representative_ok :
    fourEntry979.ok (fourStrip2_36.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry981_representative_ok :
    fourEntry981.ok (fourStrip2_36.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry983_representative_ok :
    fourEntry983.ok (fourStrip2_36.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_36Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_36Cases h).ok (fourStrip2_36.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry972_representative_ok
  · exact fourEntry973_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry973
      (c := fourStrip2_36.withThreshold 3) (c' := fourStrip2_36.withThreshold 2) (r := 2) rfl
      fourEntry973_representative_ok
  · exact fourEntry975_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry975
      (c := fourStrip2_36.withThreshold 5) (c' := fourStrip2_36.withThreshold 4) (r := 2) rfl
      fourEntry975_representative_ok
  · exact fourEntry977_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry977
      (c := fourStrip2_36.withThreshold 7) (c' := fourStrip2_36.withThreshold 6) (r := 2) rfl
      fourEntry977_representative_ok
  · exact fourEntry979_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry979
      (c := fourStrip2_36.withThreshold 9) (c' := fourStrip2_36.withThreshold 8) (r := 2) rfl
      fourEntry979_representative_ok
  · exact fourEntry981_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry981
      (c := fourStrip2_36.withThreshold 11) (c' := fourStrip2_36.withThreshold 10) (r := 2) rfl
      fourEntry981_representative_ok
  · exact fourEntry983_representative_ok

def checkedFourStrip2_36 : CheckedFourStrip := ⟨fourStrip2_36, 2, fourStrip2_36Cases, fourStrip2_36Cases_ok⟩

end Erdos361.Certificates.Row24Signed
