module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_31 : Cell := ⟨(397 / 896), (22432 / 50625), (800051 / 17000000), (81 / 680), (-30419833 / 374000000), (779679 / 1870000), 1⟩

def fourEntry912 : ClassEvidence := .empty [(1, (524475000 / 520908611)), (2, (81000000 / 30641683)), (6, (40500000 / 30641683)), (7, (40500000 / 30641683)), (10, (40500000 / 30641683))]

def fourEntry913 : ClassEvidence := .empty [(1, (50625 / 28193)), (6, (50625 / 28193)), (7, (50625 / 28193)), (11, (50625 / 28193))]

def fourEntry914 : ClassEvidence := fourEntry913

def fourEntry915 : ClassEvidence := .empty [(1, (694444995000 / 132565727201)), (3, (44550000000 / 7797983953)), (6, (22275000000 / 7797983953)), (7, (22275000000 / 7797983953)), (12, (22275000000 / 7797983953))]

def fourEntry916 : ClassEvidence := fourEntry915

def fourEntry917 : ClassEvidence := .empty [(1, (505107495000 / 27123907201)), (3, (44550000000 / 1595523953)), (6, (11137500000 / 1595523953)), (7, (11137500000 / 1595523953)), (13, (11137500000 / 1595523953))]

def fourEntry918 : ClassEvidence := fourEntry917

def fourEntry919 : ClassEvidence := .empty [(0, (23765571200 / 283121663)), (3, (11424000000 / 25738333)), (4, (15232000000 / 25738333)), (5, (2856000000 / 25738333)), (13, (476000000 / 25738333))]

def fourEntry920 : ClassEvidence := fourEntry919

def fourEntry921 : ClassEvidence := .empty [(0, (23765571200 / 283121663)), (3, (11424000000 / 25738333)), (4, (15232000000 / 25738333)), (5, (2856000000 / 25738333)), (13, (476000000 / 25738333))]

def fourEntry922 : ClassEvidence := fourEntry921

def fourEntry923 : ClassEvidence := .empty [(0, (23765571200 / 283121663)), (3, (11424000000 / 25738333)), (4, (15232000000 / 25738333)), (5, (2856000000 / 25738333)), (13, (476000000 / 25738333))]

def fourStrip2_31Cases : ℕ → ClassEvidence
  | 1 => fourEntry912
  | 2 => fourEntry913
  | 3 => fourEntry914
  | 4 => fourEntry915
  | 5 => fourEntry916
  | 6 => fourEntry917
  | 7 => fourEntry918
  | 8 => fourEntry919
  | 9 => fourEntry920
  | 10 => fourEntry921
  | 11 => fourEntry922
  | 12 => fourEntry923
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry912_representative_ok :
    fourEntry912.ok (fourStrip2_31.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry913_representative_ok :
    fourEntry913.ok (fourStrip2_31.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry915_representative_ok :
    fourEntry915.ok (fourStrip2_31.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry917_representative_ok :
    fourEntry917.ok (fourStrip2_31.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry919_representative_ok :
    fourEntry919.ok (fourStrip2_31.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry921_representative_ok :
    fourEntry921.ok (fourStrip2_31.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry923_representative_ok :
    fourEntry923.ok (fourStrip2_31.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_31Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_31Cases h).ok (fourStrip2_31.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry912_representative_ok
  · exact fourEntry913_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry913
      (c := fourStrip2_31.withThreshold 3) (c' := fourStrip2_31.withThreshold 2) (r := 2) rfl
      fourEntry913_representative_ok
  · exact fourEntry915_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry915
      (c := fourStrip2_31.withThreshold 5) (c' := fourStrip2_31.withThreshold 4) (r := 2) rfl
      fourEntry915_representative_ok
  · exact fourEntry917_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry917
      (c := fourStrip2_31.withThreshold 7) (c' := fourStrip2_31.withThreshold 6) (r := 2) rfl
      fourEntry917_representative_ok
  · exact fourEntry919_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry919
      (c := fourStrip2_31.withThreshold 9) (c' := fourStrip2_31.withThreshold 8) (r := 2) rfl
      fourEntry919_representative_ok
  · exact fourEntry921_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry921
      (c := fourStrip2_31.withThreshold 11) (c' := fourStrip2_31.withThreshold 10) (r := 2) rfl
      fourEntry921_representative_ok
  · exact fourEntry923_representative_ok

def checkedFourStrip2_31 : CheckedFourStrip := ⟨fourStrip2_31, 2, fourStrip2_31Cases, fourStrip2_31Cases_ok⟩

end Erdos361.Certificates.Row24Signed
