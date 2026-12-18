module

public import Erdos361.Exact.ElevenSideLevStrict
public import Erdos361.UpperBound.Rows.Row26.G27ShortData
public import Erdos361.UpperBound.Rows.Row26.G27ShellData
import Mathlib.Tactic.IntervalCases

/-! # Strict Lev scores on the right of seven twenty-thirds -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem g27ShortEarly_strict : g27ShortEarly.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, g27ShortEarly.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem g27ShortMiddle_strict : g27ShortMiddle.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, g27ShortMiddle.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem g27ShortLate_strict : g27ShortLate.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, g27ShortLate.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem g27ShortMixed_strict : g27ShortMixed.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, g27ShortMixed.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem g27SixUnit_strict : g27SixUnit.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, g27SixUnit.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem g27SixStepped_strict : g27SixStepped.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, g27SixStepped.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem g27SevenStepped_strict : g27SevenStepped.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, g27SevenStepped.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

end Erdos361.Certificates.LevBranches
