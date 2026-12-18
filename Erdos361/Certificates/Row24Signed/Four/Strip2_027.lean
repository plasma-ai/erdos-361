module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_27 : Cell := ⟨(107179 / 241920), (397 / 896), (800051 / 17000000), (81 / 680), (-14754359 / 187000000), (3846987 / 9350000), 1⟩

def fourEntry864 : ClassEvidence := .empty [(1, (103600000 / 102897691)), (2, (272000000 / 102897691)), (6, (136000000 / 102897691)), (7, (136000000 / 102897691)), (10, (136000000 / 102897691))]

def fourEntry865 : ClassEvidence := .empty [(1, (896 / 499)), (6, (896 / 499)), (7, (896 / 499)), (11, (896 / 499))]

def fourEntry866 : ClassEvidence := fourEntry865

def fourEntry867 : ClassEvidence := .empty [(1, (38178501760 / 7332832221)), (3, (3808000000 / 666621111)), (6, (1904000000 / 666621111)), (7, (1904000000 / 666621111)), (12, (1904000000 / 666621111))]

def fourEntry868 : ClassEvidence := fourEntry867

def fourEntry869 : ClassEvidence := .empty [(1, (27706501760 / 1500769721)), (3, (3808000000 / 136433611)), (6, (952000000 / 136433611)), (7, (952000000 / 136433611)), (13, (952000000 / 136433611))]

def fourEntry870 : ClassEvidence := fourEntry869

def fourEntry871 : ClassEvidence := .empty [(0, (1320650714880 / 15228520373)), (3, (616896000000 / 1384410943)), (4, (822528000000 / 1384410943)), (5, (154224000000 / 1384410943)), (13, (25704000000 / 1384410943))]

def fourEntry872 : ClassEvidence := fourEntry871

def fourEntry873 : ClassEvidence := .empty [(0, (1320650714880 / 15228520373)), (3, (616896000000 / 1384410943)), (4, (822528000000 / 1384410943)), (5, (154224000000 / 1384410943)), (13, (25704000000 / 1384410943))]

def fourEntry874 : ClassEvidence := fourEntry873

def fourEntry875 : ClassEvidence := .empty [(0, (1320650714880 / 15228520373)), (3, (616896000000 / 1384410943)), (4, (822528000000 / 1384410943)), (5, (154224000000 / 1384410943)), (13, (25704000000 / 1384410943))]

def fourStrip2_27Cases : ℕ → ClassEvidence
  | 1 => fourEntry864
  | 2 => fourEntry865
  | 3 => fourEntry866
  | 4 => fourEntry867
  | 5 => fourEntry868
  | 6 => fourEntry869
  | 7 => fourEntry870
  | 8 => fourEntry871
  | 9 => fourEntry872
  | 10 => fourEntry873
  | 11 => fourEntry874
  | 12 => fourEntry875
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry864_representative_ok :
    fourEntry864.ok (fourStrip2_27.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry865_representative_ok :
    fourEntry865.ok (fourStrip2_27.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry867_representative_ok :
    fourEntry867.ok (fourStrip2_27.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry869_representative_ok :
    fourEntry869.ok (fourStrip2_27.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry871_representative_ok :
    fourEntry871.ok (fourStrip2_27.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry873_representative_ok :
    fourEntry873.ok (fourStrip2_27.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry875_representative_ok :
    fourEntry875.ok (fourStrip2_27.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_27Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_27Cases h).ok (fourStrip2_27.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry864_representative_ok
  · exact fourEntry865_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry865
      (c := fourStrip2_27.withThreshold 3) (c' := fourStrip2_27.withThreshold 2) (r := 2) rfl
      fourEntry865_representative_ok
  · exact fourEntry867_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry867
      (c := fourStrip2_27.withThreshold 5) (c' := fourStrip2_27.withThreshold 4) (r := 2) rfl
      fourEntry867_representative_ok
  · exact fourEntry869_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry869
      (c := fourStrip2_27.withThreshold 7) (c' := fourStrip2_27.withThreshold 6) (r := 2) rfl
      fourEntry869_representative_ok
  · exact fourEntry871_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry871
      (c := fourStrip2_27.withThreshold 9) (c' := fourStrip2_27.withThreshold 8) (r := 2) rfl
      fourEntry871_representative_ok
  · exact fourEntry873_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry873
      (c := fourStrip2_27.withThreshold 11) (c' := fourStrip2_27.withThreshold 10) (r := 2) rfl
      fourEntry873_representative_ok
  · exact fourEntry875_representative_ok

def checkedFourStrip2_27 : CheckedFourStrip := ⟨fourStrip2_27, 2, fourStrip2_27Cases, fourStrip2_27Cases_ok⟩

end Erdos361.Certificates.Row24Signed
