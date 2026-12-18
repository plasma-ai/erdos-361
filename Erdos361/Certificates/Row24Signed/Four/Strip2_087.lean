module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_87 : Cell := ⟨(44983 / 101250), (4 / 9), (4 / 85), (81 / 680), (-15210197 / 187000000), (779679 / 1870000), 1⟩

def fourEntry1584 : ClassEvidence := .empty [(1, (2331 / 2312)), (2, (45 / 17)), (6, (45 / 34)), (7, (45 / 34)), (10, (45 / 34))]

def fourEntry1585 : ClassEvidence := .empty [(1, (9 / 5)), (6, (9 / 5)), (7, (9 / 5)), (11, (9 / 5))]

def fourEntry1586 : ClassEvidence := fourEntry1585

def fourEntry1587 : ClassEvidence := .empty [(1, (1543211100 / 292520173)), (3, (9000000 / 1564279)), (6, (4500000 / 1564279)), (7, (4500000 / 1564279)), (12, (4500000 / 1564279))]

def fourEntry1588 : ClassEvidence := fourEntry1587

def fourEntry1589 : ClassEvidence := .empty [(1, (59076900 / 3093167)), (3, (9000000 / 314279)), (6, (2250000 / 314279)), (7, (2250000 / 314279)), (13, (2250000 / 314279))]

def fourEntry1590 : ClassEvidence := fourEntry1589

def fourEntry1591 : ClassEvidence := .empty [(0, (214845007500 / 2818169033)), (3, (66825000000 / 165774649)), (4, (89100000000 / 165774649)), (5, (16706250000 / 165774649)), (13, (2784375000 / 165774649))]

def fourEntry1592 : ClassEvidence := fourEntry1591

def fourEntry1593 : ClassEvidence := .empty [(0, (214845007500 / 2818169033)), (3, (66825000000 / 165774649)), (4, (89100000000 / 165774649)), (5, (16706250000 / 165774649)), (13, (2784375000 / 165774649))]

def fourEntry1594 : ClassEvidence := fourEntry1593

def fourEntry1595 : ClassEvidence := .empty [(0, (214845007500 / 2818169033)), (3, (66825000000 / 165774649)), (4, (89100000000 / 165774649)), (5, (16706250000 / 165774649)), (13, (2784375000 / 165774649))]

def fourStrip2_87Cases : ℕ → ClassEvidence
  | 1 => fourEntry1584
  | 2 => fourEntry1585
  | 3 => fourEntry1586
  | 4 => fourEntry1587
  | 5 => fourEntry1588
  | 6 => fourEntry1589
  | 7 => fourEntry1590
  | 8 => fourEntry1591
  | 9 => fourEntry1592
  | 10 => fourEntry1593
  | 11 => fourEntry1594
  | 12 => fourEntry1595
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1584_representative_ok :
    fourEntry1584.ok (fourStrip2_87.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1585_representative_ok :
    fourEntry1585.ok (fourStrip2_87.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1587_representative_ok :
    fourEntry1587.ok (fourStrip2_87.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1589_representative_ok :
    fourEntry1589.ok (fourStrip2_87.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1591_representative_ok :
    fourEntry1591.ok (fourStrip2_87.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1593_representative_ok :
    fourEntry1593.ok (fourStrip2_87.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1595_representative_ok :
    fourEntry1595.ok (fourStrip2_87.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_87Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_87Cases h).ok (fourStrip2_87.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1584_representative_ok
  · exact fourEntry1585_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1585
      (c := fourStrip2_87.withThreshold 3) (c' := fourStrip2_87.withThreshold 2) (r := 2) rfl
      fourEntry1585_representative_ok
  · exact fourEntry1587_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1587
      (c := fourStrip2_87.withThreshold 5) (c' := fourStrip2_87.withThreshold 4) (r := 2) rfl
      fourEntry1587_representative_ok
  · exact fourEntry1589_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1589
      (c := fourStrip2_87.withThreshold 7) (c' := fourStrip2_87.withThreshold 6) (r := 2) rfl
      fourEntry1589_representative_ok
  · exact fourEntry1591_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1591
      (c := fourStrip2_87.withThreshold 9) (c' := fourStrip2_87.withThreshold 8) (r := 2) rfl
      fourEntry1591_representative_ok
  · exact fourEntry1593_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1593
      (c := fourStrip2_87.withThreshold 11) (c' := fourStrip2_87.withThreshold 10) (r := 2) rfl
      fourEntry1593_representative_ok
  · exact fourEntry1595_representative_ok

def checkedFourStrip2_87 : CheckedFourStrip := ⟨fourStrip2_87, 2, fourStrip2_87Cases, fourStrip2_87Cases_ok⟩

end Erdos361.Certificates.Row24Signed
