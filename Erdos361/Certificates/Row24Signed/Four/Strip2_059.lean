module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_59 : Cell := ⟨(6709 / 15120), (22466 / 50625), (800017 / 17000000), (81 / 680), (-30420207 / 374000000), (779679 / 1870000), 1⟩

def fourEntry1248 : ClassEvidence := .empty [(1, (524475000 / 520553617)), (2, (81000000 / 30620801)), (6, (40500000 / 30620801)), (7, (40500000 / 30620801)), (10, (40500000 / 30620801))]

def fourEntry1249 : ClassEvidence := .empty [(1, (50625 / 28159)), (6, (50625 / 28159)), (7, (50625 / 28159)), (11, (50625 / 28159))]

def fourEntry1250 : ClassEvidence := fourEntry1249

def fourEntry1251 : ClassEvidence := .empty [(1, (694444995000 / 132100091863)), (3, (44550000000 / 7770593639)), (6, (22275000000 / 7770593639)), (7, (22275000000 / 7770593639)), (12, (22275000000 / 7770593639))]

def fourEntry1252 : ClassEvidence := fourEntry1251

def fourEntry1253 : ClassEvidence := .empty [(1, (505107495000 / 26785431863)), (3, (44550000000 / 1575613639)), (6, (11137500000 / 1575613639)), (7, (11137500000 / 1575613639)), (13, (11137500000 / 1575613639))]

def fourEntry1254 : ClassEvidence := fourEntry1253

def fourEntry1255 : ClassEvidence := .empty [(0, (80208802800 / 1007018573)), (3, (38556000000 / 91547143)), (4, (51408000000 / 91547143)), (5, (9639000000 / 91547143)), (13, (1606500000 / 91547143))]

def fourEntry1256 : ClassEvidence := fourEntry1255

def fourEntry1257 : ClassEvidence := .empty [(0, (80208802800 / 1007018573)), (3, (38556000000 / 91547143)), (4, (51408000000 / 91547143)), (5, (9639000000 / 91547143)), (13, (1606500000 / 91547143))]

def fourEntry1258 : ClassEvidence := fourEntry1257

def fourEntry1259 : ClassEvidence := .empty [(0, (80208802800 / 1007018573)), (3, (38556000000 / 91547143)), (4, (51408000000 / 91547143)), (5, (9639000000 / 91547143)), (13, (1606500000 / 91547143))]

def fourStrip2_59Cases : ℕ → ClassEvidence
  | 1 => fourEntry1248
  | 2 => fourEntry1249
  | 3 => fourEntry1250
  | 4 => fourEntry1251
  | 5 => fourEntry1252
  | 6 => fourEntry1253
  | 7 => fourEntry1254
  | 8 => fourEntry1255
  | 9 => fourEntry1256
  | 10 => fourEntry1257
  | 11 => fourEntry1258
  | 12 => fourEntry1259
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1248_representative_ok :
    fourEntry1248.ok (fourStrip2_59.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1249_representative_ok :
    fourEntry1249.ok (fourStrip2_59.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1251_representative_ok :
    fourEntry1251.ok (fourStrip2_59.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1253_representative_ok :
    fourEntry1253.ok (fourStrip2_59.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1255_representative_ok :
    fourEntry1255.ok (fourStrip2_59.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1257_representative_ok :
    fourEntry1257.ok (fourStrip2_59.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1259_representative_ok :
    fourEntry1259.ok (fourStrip2_59.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_59Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_59Cases h).ok (fourStrip2_59.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1248_representative_ok
  · exact fourEntry1249_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1249
      (c := fourStrip2_59.withThreshold 3) (c' := fourStrip2_59.withThreshold 2) (r := 2) rfl
      fourEntry1249_representative_ok
  · exact fourEntry1251_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1251
      (c := fourStrip2_59.withThreshold 5) (c' := fourStrip2_59.withThreshold 4) (r := 2) rfl
      fourEntry1251_representative_ok
  · exact fourEntry1253_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1253
      (c := fourStrip2_59.withThreshold 7) (c' := fourStrip2_59.withThreshold 6) (r := 2) rfl
      fourEntry1253_representative_ok
  · exact fourEntry1255_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1255
      (c := fourStrip2_59.withThreshold 9) (c' := fourStrip2_59.withThreshold 8) (r := 2) rfl
      fourEntry1255_representative_ok
  · exact fourEntry1257_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1257
      (c := fourStrip2_59.withThreshold 11) (c' := fourStrip2_59.withThreshold 10) (r := 2) rfl
      fourEntry1257_representative_ok
  · exact fourEntry1259_representative_ok

def checkedFourStrip2_59 : CheckedFourStrip := ⟨fourStrip2_59, 2, fourStrip2_59Cases, fourStrip2_59Cases_ok⟩

end Erdos361.Certificates.Row24Signed
