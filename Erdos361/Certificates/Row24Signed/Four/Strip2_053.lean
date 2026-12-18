module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_53 : Cell := ⟨(8983 / 20250), (6709 / 15120), (-30420207 / 374000000), (779679 / 1870000), (-21772199 / 149600000), (2116287 / 3740000), 1⟩

def fourEntry1176 : ClassEvidence := .empty [(1, (11742267600 / 53976918809)), (2, (12852000000 / 4906992619)), (6, (6426000000 / 4906992619)), (7, (6426000000 / 4906992619)), (10, (6426000000 / 4906992619))]

def fourEntry1177 : ClassEvidence := .empty [(1, (15120 / 8411)), (6, (15120 / 8411)), (7, (15120 / 8411)), (11, (15120 / 8411))]

def fourEntry1178 : ClassEvidence := fourEntry1177

def fourEntry1179 : ClassEvidence := .empty [(1, (60272659440 / 9760291739)), (3, (5140800000 / 887299249)), (6, (2570400000 / 887299249)), (7, (2570400000 / 887299249)), (12, (2570400000 / 887299249))]

def fourEntry1180 : ClassEvidence := fourEntry1179

def fourEntry1181 : ClassEvidence := .empty [(1, (46135459440 / 1896006739)), (3, (5140800000 / 172364249)), (6, (1285200000 / 172364249)), (7, (1285200000 / 172364249)), (13, (1285200000 / 172364249))]

def fourEntry1182 : ClassEvidence := fourEntry1181

def fourEntry1183 : ClassEvidence := .empty [(0, (36542259000 / 448935473)), (3, (53460000000 / 26407969)), (4, (71280000000 / 26407969)), (5, (13365000000 / 26407969)), (13, (2227500000 / 26407969))]

def fourEntry1184 : ClassEvidence := fourEntry1183

def fourEntry1185 : ClassEvidence := .empty [(0, (36542259000 / 448935473)), (3, (53460000000 / 26407969)), (4, (71280000000 / 26407969)), (5, (13365000000 / 26407969)), (13, (2227500000 / 26407969))]

def fourEntry1186 : ClassEvidence := fourEntry1185

def fourEntry1187 : ClassEvidence := .empty [(0, (36542259000 / 448935473)), (3, (53460000000 / 26407969)), (4, (71280000000 / 26407969)), (5, (13365000000 / 26407969)), (13, (2227500000 / 26407969))]

def fourStrip2_53Cases : ℕ → ClassEvidence
  | 1 => fourEntry1176
  | 2 => fourEntry1177
  | 3 => fourEntry1178
  | 4 => fourEntry1179
  | 5 => fourEntry1180
  | 6 => fourEntry1181
  | 7 => fourEntry1182
  | 8 => fourEntry1183
  | 9 => fourEntry1184
  | 10 => fourEntry1185
  | 11 => fourEntry1186
  | 12 => fourEntry1187
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1176_representative_ok :
    fourEntry1176.ok (fourStrip2_53.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1177_representative_ok :
    fourEntry1177.ok (fourStrip2_53.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1179_representative_ok :
    fourEntry1179.ok (fourStrip2_53.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1181_representative_ok :
    fourEntry1181.ok (fourStrip2_53.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1183_representative_ok :
    fourEntry1183.ok (fourStrip2_53.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1185_representative_ok :
    fourEntry1185.ok (fourStrip2_53.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1187_representative_ok :
    fourEntry1187.ok (fourStrip2_53.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_53Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_53Cases h).ok (fourStrip2_53.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1176_representative_ok
  · exact fourEntry1177_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1177
      (c := fourStrip2_53.withThreshold 3) (c' := fourStrip2_53.withThreshold 2) (r := 2) rfl
      fourEntry1177_representative_ok
  · exact fourEntry1179_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1179
      (c := fourStrip2_53.withThreshold 5) (c' := fourStrip2_53.withThreshold 4) (r := 2) rfl
      fourEntry1179_representative_ok
  · exact fourEntry1181_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1181
      (c := fourStrip2_53.withThreshold 7) (c' := fourStrip2_53.withThreshold 6) (r := 2) rfl
      fourEntry1181_representative_ok
  · exact fourEntry1183_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1183
      (c := fourStrip2_53.withThreshold 9) (c' := fourStrip2_53.withThreshold 8) (r := 2) rfl
      fourEntry1183_representative_ok
  · exact fourEntry1185_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1185
      (c := fourStrip2_53.withThreshold 11) (c' := fourStrip2_53.withThreshold 10) (r := 2) rfl
      fourEntry1185_representative_ok
  · exact fourEntry1187_representative_ok

def checkedFourStrip2_53 : CheckedFourStrip := ⟨fourStrip2_53, 2, fourStrip2_53Cases, fourStrip2_53Cases_ok⟩

end Erdos361.Certificates.Row24Signed
