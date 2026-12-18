module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_52 : Cell := ⟨(8983 / 20250), (6709 / 15120), (800017 / 17000000), (81 / 680), (-30420207 / 374000000), (779679 / 1870000), 1⟩

def fourEntry1164 : ClassEvidence := .empty [(1, (349650000 / 347055293)), (2, (918000000 / 347055293)), (6, (459000000 / 347055293)), (7, (459000000 / 347055293)), (10, (459000000 / 347055293))]

def fourEntry1165 : ClassEvidence := .empty [(1, (15120 / 8411)), (6, (15120 / 8411)), (7, (15120 / 8411)), (11, (15120 / 8411))]

def fourEntry1166 : ClassEvidence := fourEntry1165

def fourEntry1167 : ClassEvidence := .empty [(1, (129629732400 / 24665931191)), (3, (12852000000 / 2242357381)), (6, (6426000000 / 2242357381)), (7, (6426000000 / 2242357381)), (12, (6426000000 / 2242357381))]

def fourEntry1168 : ClassEvidence := fourEntry1167

def fourEntry1169 : ClassEvidence := .empty [(1, (94286732400 / 5005218691)), (3, (12852000000 / 455019881)), (6, (3213000000 / 455019881)), (7, (3213000000 / 455019881)), (13, (3213000000 / 455019881))]

def fourEntry1170 : ClassEvidence := fourEntry1169

def fourEntry1171 : ClassEvidence := .empty [(0, (85938003000 / 1069324021)), (3, (26730000000 / 62901413)), (4, (35640000000 / 62901413)), (5, (6682500000 / 62901413)), (13, (1113750000 / 62901413))]

def fourEntry1172 : ClassEvidence := fourEntry1171

def fourEntry1173 : ClassEvidence := .empty [(0, (85938003000 / 1069324021)), (3, (26730000000 / 62901413)), (4, (35640000000 / 62901413)), (5, (6682500000 / 62901413)), (13, (1113750000 / 62901413))]

def fourEntry1174 : ClassEvidence := fourEntry1173

def fourEntry1175 : ClassEvidence := .empty [(0, (85938003000 / 1069324021)), (3, (26730000000 / 62901413)), (4, (35640000000 / 62901413)), (5, (6682500000 / 62901413)), (13, (1113750000 / 62901413))]

def fourStrip2_52Cases : ℕ → ClassEvidence
  | 1 => fourEntry1164
  | 2 => fourEntry1165
  | 3 => fourEntry1166
  | 4 => fourEntry1167
  | 5 => fourEntry1168
  | 6 => fourEntry1169
  | 7 => fourEntry1170
  | 8 => fourEntry1171
  | 9 => fourEntry1172
  | 10 => fourEntry1173
  | 11 => fourEntry1174
  | 12 => fourEntry1175
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1164_representative_ok :
    fourEntry1164.ok (fourStrip2_52.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1165_representative_ok :
    fourEntry1165.ok (fourStrip2_52.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1167_representative_ok :
    fourEntry1167.ok (fourStrip2_52.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1169_representative_ok :
    fourEntry1169.ok (fourStrip2_52.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1171_representative_ok :
    fourEntry1171.ok (fourStrip2_52.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1173_representative_ok :
    fourEntry1173.ok (fourStrip2_52.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1175_representative_ok :
    fourEntry1175.ok (fourStrip2_52.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_52Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_52Cases h).ok (fourStrip2_52.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1164_representative_ok
  · exact fourEntry1165_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1165
      (c := fourStrip2_52.withThreshold 3) (c' := fourStrip2_52.withThreshold 2) (r := 2) rfl
      fourEntry1165_representative_ok
  · exact fourEntry1167_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1167
      (c := fourStrip2_52.withThreshold 5) (c' := fourStrip2_52.withThreshold 4) (r := 2) rfl
      fourEntry1167_representative_ok
  · exact fourEntry1169_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1169
      (c := fourStrip2_52.withThreshold 7) (c' := fourStrip2_52.withThreshold 6) (r := 2) rfl
      fourEntry1169_representative_ok
  · exact fourEntry1171_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1171
      (c := fourStrip2_52.withThreshold 9) (c' := fourStrip2_52.withThreshold 8) (r := 2) rfl
      fourEntry1171_representative_ok
  · exact fourEntry1173_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1173
      (c := fourStrip2_52.withThreshold 11) (c' := fourStrip2_52.withThreshold 10) (r := 2) rfl
      fourEntry1173_representative_ok
  · exact fourEntry1175_representative_ok

def checkedFourStrip2_52 : CheckedFourStrip := ⟨fourStrip2_52, 2, fourStrip2_52Cases, fourStrip2_52Cases_ok⟩

end Erdos361.Certificates.Row24Signed
