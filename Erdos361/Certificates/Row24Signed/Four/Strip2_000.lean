module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_0 : Cell := ⟨(36989 / 84000), (7432 / 16875), (-3277847 / 17000000), (8991 / 13600), (-60268313 / 139000000), (4242 / 3475), 1⟩

def fourEntry516 : ClassEvidence := .empty [(0, (131460000 / 308551129)), (2, (816000000 / 308551129)), (6, (408000000 / 308551129)), (7, (408000000 / 308551129)), (10, (408000000 / 308551129))]

def fourEntry517 : ClassEvidence := .empty [(1, (16875 / 9443)), (6, (16875 / 9443)), (7, (16875 / 9443)), (11, (16875 / 9443))]

def fourEntry518 : ClassEvidence := fourEntry517

def fourEntry519 : ClassEvidence := .empty [(1, (1291572000 / 131921447)), (3, (750600000 / 131921447)), (6, (375300000 / 131921447)), (7, (375300000 / 131921447)), (12, (375300000 / 131921447))]

def fourEntry520 : ClassEvidence := fourEntry519

def fourEntry521 : ClassEvidence := .empty [(1, (1103922000 / 26915287)), (3, (750600000 / 26915287)), (6, (187650000 / 26915287)), (7, (187650000 / 26915287)), (13, (187650000 / 26915287))]

def fourEntry522 : ClassEvidence := fourEntry521

def fourEntry523 : ClassEvidence := .empty [(1, (15224976000 / 33391)), (3, (24769800000 / 33391)), (4, (33026400000 / 33391)), (5, (6192450000 / 33391)), (13, (1032075000 / 33391))]

def fourEntry524 : ClassEvidence := fourEntry523

def fourEntry525 : ClassEvidence := .empty [(1, (15224976000 / 33391)), (3, (24769800000 / 33391)), (4, (33026400000 / 33391)), (5, (6192450000 / 33391)), (13, (1032075000 / 33391))]

def fourEntry526 : ClassEvidence := fourEntry525

def fourEntry527 : ClassEvidence := .empty [(1, (15224976000 / 33391)), (3, (24769800000 / 33391)), (4, (33026400000 / 33391)), (5, (6192450000 / 33391)), (13, (1032075000 / 33391))]

def fourStrip2_0Cases : ℕ → ClassEvidence
  | 1 => fourEntry516
  | 2 => fourEntry517
  | 3 => fourEntry518
  | 4 => fourEntry519
  | 5 => fourEntry520
  | 6 => fourEntry521
  | 7 => fourEntry522
  | 8 => fourEntry523
  | 9 => fourEntry524
  | 10 => fourEntry525
  | 11 => fourEntry526
  | 12 => fourEntry527
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry516_representative_ok :
    fourEntry516.ok (fourStrip2_0.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry517_representative_ok :
    fourEntry517.ok (fourStrip2_0.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry519_representative_ok :
    fourEntry519.ok (fourStrip2_0.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry521_representative_ok :
    fourEntry521.ok (fourStrip2_0.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry523_representative_ok :
    fourEntry523.ok (fourStrip2_0.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry525_representative_ok :
    fourEntry525.ok (fourStrip2_0.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry527_representative_ok :
    fourEntry527.ok (fourStrip2_0.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_0Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_0Cases h).ok (fourStrip2_0.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry516_representative_ok
  · exact fourEntry517_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry517
      (c := fourStrip2_0.withThreshold 3) (c' := fourStrip2_0.withThreshold 2) (r := 2) rfl
      fourEntry517_representative_ok
  · exact fourEntry519_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry519
      (c := fourStrip2_0.withThreshold 5) (c' := fourStrip2_0.withThreshold 4) (r := 2) rfl
      fourEntry519_representative_ok
  · exact fourEntry521_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry521
      (c := fourStrip2_0.withThreshold 7) (c' := fourStrip2_0.withThreshold 6) (r := 2) rfl
      fourEntry521_representative_ok
  · exact fourEntry523_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry523
      (c := fourStrip2_0.withThreshold 9) (c' := fourStrip2_0.withThreshold 8) (r := 2) rfl
      fourEntry523_representative_ok
  · exact fourEntry525_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry525
      (c := fourStrip2_0.withThreshold 11) (c' := fourStrip2_0.withThreshold 10) (r := 2) rfl
      fourEntry525_representative_ok
  · exact fourEntry527_representative_ok

def checkedFourStrip2_0 : CheckedFourStrip := ⟨fourStrip2_0, 2, fourStrip2_0Cases, fourStrip2_0Cases_ok⟩

end Erdos361.Certificates.Row24Signed
