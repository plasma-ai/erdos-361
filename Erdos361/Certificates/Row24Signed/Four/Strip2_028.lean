module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_28 : Cell := ⟨(107179 / 241920), (397 / 896), (-14754359 / 187000000), (3846987 / 9350000), (-26531819 / 187000000), (10427211 / 18700000), 1⟩

def fourEntry876 : ClassEvidence := .empty [(1, (3709498240 / 15995417779)), (2, (3808000000 / 1454128889)), (6, (1904000000 / 1454128889)), (7, (1904000000 / 1454128889)), (10, (1904000000 / 1454128889))]

def fourEntry877 : ClassEvidence := .empty [(1, (896 / 499)), (6, (896 / 499)), (7, (896 / 499)), (11, (896 / 499))]

def fourEntry878 : ClassEvidence := fourEntry877

def fourEntry879 : ClassEvidence := .empty [(1, (88601905280 / 14516491077)), (3, (7616000000 / 1319681007)), (6, (3808000000 / 1319681007)), (7, (3808000000 / 1319681007)), (12, (3808000000 / 1319681007))]

def fourEntry880 : ClassEvidence := fourEntry879

def fourEntry881 : ClassEvidence := .empty [(1, (67657905280 / 2852366077)), (3, (7616000000 / 259306007)), (6, (1904000000 / 259306007)), (7, (1904000000 / 259306007)), (13, (1904000000 / 259306007))]

def fourEntry882 : ClassEvidence := fourEntry881

def fourEntry883 : ClassEvidence := .empty [(0, (657627344640 / 6381152437)), (3, (1233792000000 / 580104767)), (4, (1645056000000 / 580104767)), (5, (308448000000 / 580104767)), (13, (51408000000 / 580104767))]

def fourEntry884 : ClassEvidence := fourEntry883

def fourEntry885 : ClassEvidence := .empty [(0, (657627344640 / 6381152437)), (3, (1233792000000 / 580104767)), (4, (1645056000000 / 580104767)), (5, (308448000000 / 580104767)), (13, (51408000000 / 580104767))]

def fourEntry886 : ClassEvidence := fourEntry885

def fourEntry887 : ClassEvidence := .empty [(0, (657627344640 / 6381152437)), (3, (1233792000000 / 580104767)), (4, (1645056000000 / 580104767)), (5, (308448000000 / 580104767)), (13, (51408000000 / 580104767))]

def fourStrip2_28Cases : ℕ → ClassEvidence
  | 1 => fourEntry876
  | 2 => fourEntry877
  | 3 => fourEntry878
  | 4 => fourEntry879
  | 5 => fourEntry880
  | 6 => fourEntry881
  | 7 => fourEntry882
  | 8 => fourEntry883
  | 9 => fourEntry884
  | 10 => fourEntry885
  | 11 => fourEntry886
  | 12 => fourEntry887
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry876_representative_ok :
    fourEntry876.ok (fourStrip2_28.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry877_representative_ok :
    fourEntry877.ok (fourStrip2_28.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry879_representative_ok :
    fourEntry879.ok (fourStrip2_28.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry881_representative_ok :
    fourEntry881.ok (fourStrip2_28.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry883_representative_ok :
    fourEntry883.ok (fourStrip2_28.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry885_representative_ok :
    fourEntry885.ok (fourStrip2_28.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry887_representative_ok :
    fourEntry887.ok (fourStrip2_28.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_28Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_28Cases h).ok (fourStrip2_28.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry876_representative_ok
  · exact fourEntry877_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry877
      (c := fourStrip2_28.withThreshold 3) (c' := fourStrip2_28.withThreshold 2) (r := 2) rfl
      fourEntry877_representative_ok
  · exact fourEntry879_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry879
      (c := fourStrip2_28.withThreshold 5) (c' := fourStrip2_28.withThreshold 4) (r := 2) rfl
      fourEntry879_representative_ok
  · exact fourEntry881_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry881
      (c := fourStrip2_28.withThreshold 7) (c' := fourStrip2_28.withThreshold 6) (r := 2) rfl
      fourEntry881_representative_ok
  · exact fourEntry883_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry883
      (c := fourStrip2_28.withThreshold 9) (c' := fourStrip2_28.withThreshold 8) (r := 2) rfl
      fourEntry883_representative_ok
  · exact fourEntry885_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry885
      (c := fourStrip2_28.withThreshold 11) (c' := fourStrip2_28.withThreshold 10) (r := 2) rfl
      fourEntry885_representative_ok
  · exact fourEntry887_representative_ok

def checkedFourStrip2_28 : CheckedFourStrip := ⟨fourStrip2_28, 2, fourStrip2_28Cases, fourStrip2_28Cases_ok⟩

end Erdos361.Certificates.Row24Signed
