module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip1_29 : Cell := ⟨(44779 / 101250), (743 / 1680), (-3277847 / 17000000), (8991 / 13600), (-9441143 / 46750000), (1031433 / 1496000), 1⟩

def fourEntry348 : ClassEvidence := .empty [(1, (1680 / 937)), (6, (1680 / 937)), (7, (1680 / 937)), (10, (1680 / 937))]

def fourEntry349 : ClassEvidence := fourEntry348

def fourEntry350 : ClassEvidence := fourEntry348

def fourEntry351 : ClassEvidence := .empty [(1, (59028186000 / 2290978217)), (3, (5712000000 / 208270747)), (6, (1428000000 / 208270747)), (7, (1428000000 / 208270747)), (11, (1428000000 / 208270747))]

def fourEntry352 : ClassEvidence := fourEntry351

def fourEntry353 : ClassEvidence := fourEntry351

def fourEntry354 : ClassEvidence := fourEntry351

def fourEntry355 : ClassEvidence := .empty [(1, (15720558000 / 412084651)), (3, (17136000000 / 37462241)), (4, (22848000000 / 37462241)), (5, (4284000000 / 37462241)), (11, (714000000 / 37462241))]

def fourEntry356 : ClassEvidence := fourEntry355

def fourEntry357 : ClassEvidence := fourEntry355

def fourEntry358 : ClassEvidence := fourEntry355

def fourEntry359 : ClassEvidence := .empty [(1, (15720558000 / 412084651)), (3, (17136000000 / 37462241)), (4, (22848000000 / 37462241)), (5, (4284000000 / 37462241)), (11, (714000000 / 37462241))]

def fourStrip1_29Cases : ℕ → ClassEvidence
  | 1 => fourEntry348
  | 2 => fourEntry349
  | 3 => fourEntry350
  | 4 => fourEntry351
  | 5 => fourEntry352
  | 6 => fourEntry353
  | 7 => fourEntry354
  | 8 => fourEntry355
  | 9 => fourEntry356
  | 10 => fourEntry357
  | 11 => fourEntry358
  | 12 => fourEntry359
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry348_representative_ok :
    fourEntry348.ok (fourStrip1_29.withThreshold 1) 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry351_representative_ok :
    fourEntry351.ok (fourStrip1_29.withThreshold 4) 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry355_representative_ok :
    fourEntry355.ok (fourStrip1_29.withThreshold 8) 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry359_representative_ok :
    fourEntry359.ok (fourStrip1_29.withThreshold 12) 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip1_29Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip1_29Cases h).ok (fourStrip1_29.withThreshold h) 1 = true := by
  interval_cases h
  · exact fourEntry348_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry348
      (c := fourStrip1_29.withThreshold 2) (c' := fourStrip1_29.withThreshold 1) (r := 1) rfl
      fourEntry348_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry348
      (c := fourStrip1_29.withThreshold 3) (c' := fourStrip1_29.withThreshold 1) (r := 1) rfl
      fourEntry348_representative_ok
  · exact fourEntry351_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry351
      (c := fourStrip1_29.withThreshold 5) (c' := fourStrip1_29.withThreshold 4) (r := 1) rfl
      fourEntry351_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry351
      (c := fourStrip1_29.withThreshold 6) (c' := fourStrip1_29.withThreshold 4) (r := 1) rfl
      fourEntry351_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry351
      (c := fourStrip1_29.withThreshold 7) (c' := fourStrip1_29.withThreshold 4) (r := 1) rfl
      fourEntry351_representative_ok
  · exact fourEntry355_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry355
      (c := fourStrip1_29.withThreshold 9) (c' := fourStrip1_29.withThreshold 8) (r := 1) rfl
      fourEntry355_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry355
      (c := fourStrip1_29.withThreshold 10) (c' := fourStrip1_29.withThreshold 8) (r := 1) rfl
      fourEntry355_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry355
      (c := fourStrip1_29.withThreshold 11) (c' := fourStrip1_29.withThreshold 8) (r := 1) rfl
      fourEntry355_representative_ok
  · exact fourEntry359_representative_ok

def checkedFourStrip1_29 : CheckedFourStrip := ⟨fourStrip1_29, 1, fourStrip1_29Cases, fourStrip1_29Cases_ok⟩

end Erdos361.Certificates.Row24Signed
