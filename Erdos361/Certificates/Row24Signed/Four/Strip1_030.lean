module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip1_30 : Cell := ⟨(44779 / 101250), (743 / 1680), (-9441143 / 46750000), (1031433 / 1496000), (-77237399 / 374000000), (2105289 / 2992000), 1⟩

def fourEntry360 : ClassEvidence := .empty [(1, (1680 / 937)), (6, (1680 / 937)), (7, (1680 / 937)), (10, (1680 / 937))]

def fourEntry361 : ClassEvidence := fourEntry360

def fourEntry362 : ClassEvidence := fourEntry360

def fourEntry363 : ClassEvidence := .empty [(1, (119838138000 / 4367922889)), (3, (11424000000 / 397083899)), (6, (2856000000 / 397083899)), (7, (2856000000 / 397083899)), (11, (2856000000 / 397083899))]

def fourEntry364 : ClassEvidence := fourEntry363

def fourEntry365 : ClassEvidence := fourEntry363

def fourEntry366 : ClassEvidence := fourEntry363

def fourEntry367 : ClassEvidence := .empty [(1, (36786414000 / 182068667)), (3, (34272000000 / 16551697)), (4, (45696000000 / 16551697)), (5, (8568000000 / 16551697)), (11, (1428000000 / 16551697))]

def fourEntry368 : ClassEvidence := fourEntry367

def fourEntry369 : ClassEvidence := fourEntry367

def fourEntry370 : ClassEvidence := fourEntry367

def fourEntry371 : ClassEvidence := .empty [(1, (36786414000 / 182068667)), (3, (34272000000 / 16551697)), (4, (45696000000 / 16551697)), (5, (8568000000 / 16551697)), (11, (1428000000 / 16551697))]

def fourStrip1_30Cases : ℕ → ClassEvidence
  | 1 => fourEntry360
  | 2 => fourEntry361
  | 3 => fourEntry362
  | 4 => fourEntry363
  | 5 => fourEntry364
  | 6 => fourEntry365
  | 7 => fourEntry366
  | 8 => fourEntry367
  | 9 => fourEntry368
  | 10 => fourEntry369
  | 11 => fourEntry370
  | 12 => fourEntry371
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry360_representative_ok :
    fourEntry360.ok (fourStrip1_30.withThreshold 1) 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry363_representative_ok :
    fourEntry363.ok (fourStrip1_30.withThreshold 4) 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry367_representative_ok :
    fourEntry367.ok (fourStrip1_30.withThreshold 8) 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry371_representative_ok :
    fourEntry371.ok (fourStrip1_30.withThreshold 12) 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip1_30Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip1_30Cases h).ok (fourStrip1_30.withThreshold h) 1 = true := by
  interval_cases h
  · exact fourEntry360_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry360
      (c := fourStrip1_30.withThreshold 2) (c' := fourStrip1_30.withThreshold 1) (r := 1) rfl
      fourEntry360_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry360
      (c := fourStrip1_30.withThreshold 3) (c' := fourStrip1_30.withThreshold 1) (r := 1) rfl
      fourEntry360_representative_ok
  · exact fourEntry363_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry363
      (c := fourStrip1_30.withThreshold 5) (c' := fourStrip1_30.withThreshold 4) (r := 1) rfl
      fourEntry363_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry363
      (c := fourStrip1_30.withThreshold 6) (c' := fourStrip1_30.withThreshold 4) (r := 1) rfl
      fourEntry363_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry363
      (c := fourStrip1_30.withThreshold 7) (c' := fourStrip1_30.withThreshold 4) (r := 1) rfl
      fourEntry363_representative_ok
  · exact fourEntry367_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry367
      (c := fourStrip1_30.withThreshold 9) (c' := fourStrip1_30.withThreshold 8) (r := 1) rfl
      fourEntry367_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry367
      (c := fourStrip1_30.withThreshold 10) (c' := fourStrip1_30.withThreshold 8) (r := 1) rfl
      fourEntry367_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry367
      (c := fourStrip1_30.withThreshold 11) (c' := fourStrip1_30.withThreshold 8) (r := 1) rfl
      fourEntry367_representative_ok
  · exact fourEntry371_representative_ok

def checkedFourStrip1_30 : CheckedFourStrip := ⟨fourStrip1_30, 1, fourStrip1_30Cases, fourStrip1_30Cases_ok⟩

end Erdos361.Certificates.Row24Signed
