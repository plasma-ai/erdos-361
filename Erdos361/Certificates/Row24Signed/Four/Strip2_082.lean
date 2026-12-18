module

public import Erdos361.Certificates.Row24Signed.FourThresholdReuse
import Mathlib.Tactic.IntervalCases

/-! # Step-four donor strip -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourStrip2_82 : Cell := ⟨(22483 / 50625), (44983 / 101250), (4 / 85), (81 / 680), (-15210197 / 187000000), (779679 / 1870000), 1⟩

def fourEntry1524 : ClassEvidence := .empty [(1, (26223750 / 26014403)), (2, (4050000 / 1530259)), (6, (2025000 / 1530259)), (7, (2025000 / 1530259)), (10, (2025000 / 1530259))]

def fourEntry1525 : ClassEvidence := .empty [(1, (101250 / 56267)), (6, (101250 / 56267)), (7, (101250 / 56267)), (11, (101250 / 56267))]

def fourEntry1526 : ClassEvidence := fourEntry1525

def fourEntry1527 : ClassEvidence := .empty [(1, (347222497500 / 65875338011)), (3, (22275000000 / 3875019883)), (6, (11137500000 / 3875019883)), (7, (11137500000 / 3875019883)), (12, (11137500000 / 3875019883))]

def fourEntry1528 : ClassEvidence := fourEntry1527

def fourEntry1529 : ClassEvidence := .empty [(1, (13292302500 / 698194369)), (3, (22275000000 / 780334883)), (6, (5568750000 / 780334883)), (7, (5568750000 / 780334883)), (13, (5568750000 / 780334883))]

def fourEntry1530 : ClassEvidence := fourEntry1529

def fourEntry1531 : ClassEvidence := .empty [(0, (214845007500 / 2782096291)), (3, (66825000000 / 163652723)), (4, (89100000000 / 163652723)), (5, (16706250000 / 163652723)), (13, (2784375000 / 163652723))]

def fourEntry1532 : ClassEvidence := fourEntry1531

def fourEntry1533 : ClassEvidence := .empty [(0, (214845007500 / 2782096291)), (3, (66825000000 / 163652723)), (4, (89100000000 / 163652723)), (5, (16706250000 / 163652723)), (13, (2784375000 / 163652723))]

def fourEntry1534 : ClassEvidence := fourEntry1533

def fourEntry1535 : ClassEvidence := .empty [(0, (214845007500 / 2782096291)), (3, (66825000000 / 163652723)), (4, (89100000000 / 163652723)), (5, (16706250000 / 163652723)), (13, (2784375000 / 163652723))]

def fourStrip2_82Cases : ℕ → ClassEvidence
  | 1 => fourEntry1524
  | 2 => fourEntry1525
  | 3 => fourEntry1526
  | 4 => fourEntry1527
  | 5 => fourEntry1528
  | 6 => fourEntry1529
  | 7 => fourEntry1530
  | 8 => fourEntry1531
  | 9 => fourEntry1532
  | 10 => fourEntry1533
  | 11 => fourEntry1534
  | 12 => fourEntry1535
  | _ => .empty []

set_option maxHeartbeats 0 in
private theorem fourEntry1524_representative_ok :
    fourEntry1524.ok (fourStrip2_82.withThreshold 1) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1525_representative_ok :
    fourEntry1525.ok (fourStrip2_82.withThreshold 2) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1527_representative_ok :
    fourEntry1527.ok (fourStrip2_82.withThreshold 4) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1529_representative_ok :
    fourEntry1529.ok (fourStrip2_82.withThreshold 6) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1531_representative_ok :
    fourEntry1531.ok (fourStrip2_82.withThreshold 8) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1533_representative_ok :
    fourEntry1533.ok (fourStrip2_82.withThreshold 10) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem fourEntry1535_representative_ok :
    fourEntry1535.ok (fourStrip2_82.withThreshold 12) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fourStrip2_82Cases_ok (h : ℕ) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) :
    (fourStrip2_82Cases h).ok (fourStrip2_82.withThreshold h) 2 = true := by
  interval_cases h
  · exact fourEntry1524_representative_ok
  · exact fourEntry1525_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1525
      (c := fourStrip2_82.withThreshold 3) (c' := fourStrip2_82.withThreshold 2) (r := 2) rfl
      fourEntry1525_representative_ok
  · exact fourEntry1527_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1527
      (c := fourStrip2_82.withThreshold 5) (c' := fourStrip2_82.withThreshold 4) (r := 2) rfl
      fourEntry1527_representative_ok
  · exact fourEntry1529_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1529
      (c := fourStrip2_82.withThreshold 7) (c' := fourStrip2_82.withThreshold 6) (r := 2) rfl
      fourEntry1529_representative_ok
  · exact fourEntry1531_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1531
      (c := fourStrip2_82.withThreshold 9) (c' := fourStrip2_82.withThreshold 8) (r := 2) rfl
      fourEntry1531_representative_ok
  · exact fourEntry1533_representative_ok
  · exact ClassEvidence.ok_of_constraints_eq fourEntry1533
      (c := fourStrip2_82.withThreshold 11) (c' := fourStrip2_82.withThreshold 10) (r := 2) rfl
      fourEntry1533_representative_ok
  · exact fourEntry1535_representative_ok

def checkedFourStrip2_82 : CheckedFourStrip := ⟨fourStrip2_82, 2, fourStrip2_82Cases, fourStrip2_82Cases_ok⟩

end Erdos361.Certificates.Row24Signed
