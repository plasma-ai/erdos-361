module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_32 : Cell := ⟨(397 / 896), (22432 / 50625), (-30419833 / 374000000), (779679 / 1870000), (-108860621 / 748000000), (2116287 / 3740000), 1⟩

def fourEntry924 : ClassEvidence := .empty [(1, (62905005000 / 289201552799)), (2, (44550000000 / 17011856047)), (6, (22275000000 / 17011856047)), (7, (22275000000 / 17011856047)), (10, (22275000000 / 17011856047))]

def fourEntry925 : ClassEvidence := .empty [(1, (50625 / 28193)), (6, (50625 / 28193)), (7, (50625 / 28193)), (11, (50625 / 28193))]

def fourEntry926 : ClassEvidence := fourEntry925

def fourEntry927 : ClassEvidence := .empty [(1, (1614446235000 / 262429637653)), (3, (89100000000 / 15437037509)), (6, (44550000000 / 15437037509)), (7, (44550000000 / 15437037509)), (12, (44550000000 / 15437037509))]

def fourEntry928 : ClassEvidence := fourEntry927

def fourEntry929 : ClassEvidence := .empty [(1, (1235771235000 / 51545997653)), (3, (89100000000 / 3032117509)), (6, (22275000000 / 3032117509)), (7, (22275000000 / 3032117509)), (13, (22275000000 / 3032117509))]

def fourEntry930 : ClassEvidence := fourEntry929

def fourEntry931 : ClassEvidence := .empty [(0, (10105513600 / 118723231)), (3, (22848000000 / 10793021)), (4, (30464000000 / 10793021)), (5, (5712000000 / 10793021)), (13, (952000000 / 10793021))]

def fourEntry932 : ClassEvidence := fourEntry931

def fourEntry933 : ClassEvidence := .empty [(0, (10105513600 / 118723231)), (3, (22848000000 / 10793021)), (4, (30464000000 / 10793021)), (5, (5712000000 / 10793021)), (13, (952000000 / 10793021))]

def fourEntry934 : ClassEvidence := fourEntry933

def fourEntry935 : ClassEvidence := .empty [(0, (10105513600 / 118723231)), (3, (22848000000 / 10793021)), (4, (30464000000 / 10793021)), (5, (5712000000 / 10793021)), (13, (952000000 / 10793021))]

def fourStrip2_32Cases : ℕ → ClassEvidence
  | 1 => fourEntry924
  | 2 => fourEntry925
  | 3 => fourEntry926
  | 4 => fourEntry927
  | 5 => fourEntry928
  | 6 => fourEntry929
  | 7 => fourEntry930
  | 8 => fourEntry931
  | 9 => fourEntry932
  | 10 => fourEntry933
  | 11 => fourEntry934
  | 12 => fourEntry935
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry924_representative_ok :
    fourEntry924.ok (fourStrip2_32.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry925_representative_ok :
    fourEntry925.ok (fourStrip2_32.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry927_representative_ok :
    fourEntry927.ok (fourStrip2_32.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry929_representative_ok :
    fourEntry929.ok (fourStrip2_32.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry931_representative_ok :
    fourEntry931.ok (fourStrip2_32.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry933_representative_ok :
    fourEntry933.ok (fourStrip2_32.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry935_representative_ok :
    fourEntry935.ok (fourStrip2_32.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_32Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_32Cases h).ok (fourStrip2_32.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry924_representative_ok
  · exact fourEntry925_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry925
      (c := fourStrip2_32.withThreshold 3) (c' := fourStrip2_32.withThreshold 2) (r := 2) rfl
      fourEntry925_representative_ok
  · exact fourEntry927_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry927
      (c := fourStrip2_32.withThreshold 5) (c' := fourStrip2_32.withThreshold 4) (r := 2) rfl
      fourEntry927_representative_ok
  · exact fourEntry929_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry929
      (c := fourStrip2_32.withThreshold 7) (c' := fourStrip2_32.withThreshold 6) (r := 2) rfl
      fourEntry929_representative_ok
  · exact fourEntry931_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry931
      (c := fourStrip2_32.withThreshold 9) (c' := fourStrip2_32.withThreshold 8) (r := 2) rfl
      fourEntry931_representative_ok
  · exact fourEntry933_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry933
      (c := fourStrip2_32.withThreshold 11) (c' := fourStrip2_32.withThreshold 10) (r := 2) rfl
      fourEntry933_representative_ok
  · exact fourEntry935_representative_ok

def checkedFourStrip2_32 : CheckedFourStrip := ⟨fourStrip2_32, 2, fourStrip2_32Cases, fourStrip2_32Cases_ok⟩

end Erdos361.Certificates.Row24Signed
