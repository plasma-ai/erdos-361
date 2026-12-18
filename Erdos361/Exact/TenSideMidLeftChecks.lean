module

public import Erdos361.Exact.ElevenSideLevStrict
public import Erdos361.Certificates.Row26Left.FiveWindow
public import Erdos361.Certificates.Row26Left.MixedShell
public import Erdos361.Certificates.Row26Left.MixedTrim
public import Erdos361.Certificates.Row26Left.SixShell
public import Erdos361.Certificates.Row26Left.SevenShell
public import Erdos361.Certificates.Row26Left.Transition
public import Erdos361.Certificates.Row26Left.TerminalLeft
import Mathlib.Tactic.IntervalCases

/-! # Strict translated prefix checks from 133/440 to 7/23 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LevBranches

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ten_side_mid_fiveWindow_checks : fiveWindow.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, fiveWindow.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ten_side_mid_mixedShell_checks : mixedShell.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, mixedShell.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ten_side_mid_mixedTrim_checks : mixedTrim.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, mixedTrim.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ten_side_mid_sixShell_checks : sixShell.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, sixShell.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ten_side_mid_sevenShell_checks : sevenShell.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, sevenShell.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ten_side_mid_transition_checks : transition.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, transition.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ten_side_mid_terminalLeft_checks : terminalLeft.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, terminalLeft.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

end Erdos361.Reciprocal
