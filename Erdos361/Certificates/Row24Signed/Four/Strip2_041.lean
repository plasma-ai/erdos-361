module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_41 : Cell := ⟨(4469 / 10080), (7483 / 16875), (400017 / 8500000), (81 / 680), (-1521001 / 18700000), (779679 / 1870000), 1⟩

def fourEntry1032 : ClassEvidence := .empty [(1, (87412500 / 86788519)), (2, (13500000 / 5105207)), (6, (6750000 / 5105207)), (7, (6750000 / 5105207)), (10, (6750000 / 5105207))]

def fourEntry1033 : ClassEvidence := .empty [(1, (16875 / 9392)), (6, (16875 / 9392)), (7, (16875 / 9392)), (11, (16875 / 9392))]

def fourEntry1034 : ClassEvidence := fourEntry1033

def fourEntry1035 : ClassEvidence := .empty [(1, (57870416250 / 11027742461)), (3, (3712500000 / 648690733)), (6, (1856250000 / 648690733)), (7, (1856250000 / 648690733)), (12, (1856250000 / 648690733))]

def fourEntry1036 : ClassEvidence := fourEntry1035

def fourEntry1037 : ClassEvidence := .empty [(1, (42092291250 / 2246222461)), (3, (3712500000 / 132130733)), (6, (928125000 / 132130733)), (7, (928125000 / 132130733)), (13, (928125000 / 132130733))]

def fourEntry1038 : ClassEvidence := fourEntry1037

def fourEntry1039 : ClassEvidence := .empty [(0, (10694507040 / 130350671)), (3, (5140800000 / 11850061)), (4, (6854400000 / 11850061)), (5, (1285200000 / 11850061)), (13, (214200000 / 11850061))]

def fourEntry1040 : ClassEvidence := fourEntry1039

def fourEntry1041 : ClassEvidence := .empty [(0, (10694507040 / 130350671)), (3, (5140800000 / 11850061)), (4, (6854400000 / 11850061)), (5, (1285200000 / 11850061)), (13, (214200000 / 11850061))]

def fourEntry1042 : ClassEvidence := fourEntry1041

def fourEntry1043 : ClassEvidence := .empty [(0, (10694507040 / 130350671)), (3, (5140800000 / 11850061)), (4, (6854400000 / 11850061)), (5, (1285200000 / 11850061)), (13, (214200000 / 11850061))]

def fourStrip2_41Cases : ℕ → ClassEvidence
  | 1 => fourEntry1032
  | 2 => fourEntry1033
  | 3 => fourEntry1034
  | 4 => fourEntry1035
  | 5 => fourEntry1036
  | 6 => fourEntry1037
  | 7 => fourEntry1038
  | 8 => fourEntry1039
  | 9 => fourEntry1040
  | 10 => fourEntry1041
  | 11 => fourEntry1042
  | 12 => fourEntry1043
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1032_representative_ok :
    fourEntry1032.ok (fourStrip2_41.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1033_representative_ok :
    fourEntry1033.ok (fourStrip2_41.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1035_representative_ok :
    fourEntry1035.ok (fourStrip2_41.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1037_representative_ok :
    fourEntry1037.ok (fourStrip2_41.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1039_representative_ok :
    fourEntry1039.ok (fourStrip2_41.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1041_representative_ok :
    fourEntry1041.ok (fourStrip2_41.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1043_representative_ok :
    fourEntry1043.ok (fourStrip2_41.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_41Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_41Cases h).ok (fourStrip2_41.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1032_representative_ok
  · exact fourEntry1033_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1033
      (c := fourStrip2_41.withThreshold 3) (c' := fourStrip2_41.withThreshold 2) (r := 2) rfl
      fourEntry1033_representative_ok
  · exact fourEntry1035_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1035
      (c := fourStrip2_41.withThreshold 5) (c' := fourStrip2_41.withThreshold 4) (r := 2) rfl
      fourEntry1035_representative_ok
  · exact fourEntry1037_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1037
      (c := fourStrip2_41.withThreshold 7) (c' := fourStrip2_41.withThreshold 6) (r := 2) rfl
      fourEntry1037_representative_ok
  · exact fourEntry1039_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1039
      (c := fourStrip2_41.withThreshold 9) (c' := fourStrip2_41.withThreshold 8) (r := 2) rfl
      fourEntry1039_representative_ok
  · exact fourEntry1041_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1041
      (c := fourStrip2_41.withThreshold 11) (c' := fourStrip2_41.withThreshold 10) (r := 2) rfl
      fourEntry1041_representative_ok
  · exact fourEntry1043_representative_ok

def checkedFourStrip2_41 : CheckedFourStrip := ⟨fourStrip2_41, 2, fourStrip2_41Cases, fourStrip2_41Cases_ok⟩

end Erdos361.Certificates.Row24Signed
