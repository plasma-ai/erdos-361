module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip1_0 : Cell := ⟨(36989 / 84000), (7432 / 16875), (-3277847 / 17000000), (8991 / 13600), (-60268313 / 139000000), (4242 / 3475), 1⟩

def fourEntry0 : ClassEvidence := .empty [(1, (16875 / 9443)), (6, (16875 / 9443)), (7, (16875 / 9443)), (10, (16875 / 9443))]

def fourEntry1 : ClassEvidence := fourEntry0

def fourEntry2 : ClassEvidence := fourEntry0

def fourEntry3 : ClassEvidence := .empty [(1, (1103922000 / 26915287)), (3, (750600000 / 26915287)), (6, (187650000 / 26915287)), (7, (187650000 / 26915287)), (11, (187650000 / 26915287))]

def fourEntry4 : ClassEvidence := fourEntry3

def fourEntry5 : ClassEvidence := fourEntry3

def fourEntry6 : ClassEvidence := fourEntry3

def fourEntry7 : ClassEvidence := .empty [(1, (15224976000 / 33391)), (3, (24769800000 / 33391)), (4, (33026400000 / 33391)), (5, (6192450000 / 33391)), (11, (1032075000 / 33391))]

def fourEntry8 : ClassEvidence := fourEntry7

def fourEntry9 : ClassEvidence := fourEntry7

def fourEntry10 : ClassEvidence := fourEntry7

def fourEntry11 : ClassEvidence := .empty [(1, (15224976000 / 33391)), (3, (24769800000 / 33391)), (4, (33026400000 / 33391)), (5, (6192450000 / 33391)), (11, (1032075000 / 33391))]

def fourStrip1_0Cases : ℕ → ClassEvidence
  | 1 => fourEntry0
  | 2 => fourEntry1
  | 3 => fourEntry2
  | 4 => fourEntry3
  | 5 => fourEntry4
  | 6 => fourEntry5
  | 7 => fourEntry6
  | 8 => fourEntry7
  | 9 => fourEntry8
  | 10 => fourEntry9
  | 11 => fourEntry10
  | 12 => fourEntry11
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry0_representative_ok :
    fourEntry0.ok (fourStrip1_0.withThreshold 1) 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry3_representative_ok :
    fourEntry3.ok (fourStrip1_0.withThreshold 4) 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry7_representative_ok :
    fourEntry7.ok (fourStrip1_0.withThreshold 8) 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry11_representative_ok :
    fourEntry11.ok (fourStrip1_0.withThreshold 12) 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip1_0Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip1_0Cases h).ok (fourStrip1_0.withThreshold h) 1 = true := by
  interval_cases h
  · exact fourEntry0_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry0
      (c := fourStrip1_0.withThreshold 2) (c' := fourStrip1_0.withThreshold 1) (r := 1) rfl
      fourEntry0_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry0
      (c := fourStrip1_0.withThreshold 3) (c' := fourStrip1_0.withThreshold 1) (r := 1) rfl
      fourEntry0_representative_ok
  · exact fourEntry3_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry3
      (c := fourStrip1_0.withThreshold 5) (c' := fourStrip1_0.withThreshold 4) (r := 1) rfl
      fourEntry3_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry3
      (c := fourStrip1_0.withThreshold 6) (c' := fourStrip1_0.withThreshold 4) (r := 1) rfl
      fourEntry3_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry3
      (c := fourStrip1_0.withThreshold 7) (c' := fourStrip1_0.withThreshold 4) (r := 1) rfl
      fourEntry3_representative_ok
  · exact fourEntry7_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry7
      (c := fourStrip1_0.withThreshold 9) (c' := fourStrip1_0.withThreshold 8) (r := 1) rfl
      fourEntry7_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry7
      (c := fourStrip1_0.withThreshold 10) (c' := fourStrip1_0.withThreshold 8) (r := 1) rfl
      fourEntry7_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry7
      (c := fourStrip1_0.withThreshold 11) (c' := fourStrip1_0.withThreshold 8) (r := 1) rfl
      fourEntry7_representative_ok
  · exact fourEntry11_representative_ok

def checkedFourStrip1_0 : CheckedFourStrip := ⟨fourStrip1_0, 1, fourStrip1_0Cases, fourStrip1_0Cases_ok⟩

end Erdos361.Certificates.Row24Signed
