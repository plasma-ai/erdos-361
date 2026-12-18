module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives: TerminalLeft (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- The terminal strip at cutoffs up to 7/23. -/
def terminalLeft : Box where
  s0 := NQ.ofFrac 133 440
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 8 125
  a1 := NQ.ofFrac 327 5000
  clip := []
  rate := SQ.negate (SQ.ofNQ (NQ.ofFrac 5 68))
  slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 9 13))
  intercept := SQ.ofNQ (NQ.ofFrac 11 52)
  top0 := SQ.ofNQ (NQ.ofFrac 1 2)
  topS := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 2))
  divisor := 4620
  hmax := 15
  stepped := true
  dropEight := false

theorem terminalLeft_extra : terminalLeft.extraOK = true := by decide +kernel

theorem terminalLeft_step1 : terminalLeft.stepOK 1 = true := by decide +kernel

theorem terminalLeft_step2 : terminalLeft.stepOK 2 = true := by decide +kernel

theorem terminalLeft_step3 : terminalLeft.stepOK 3 = true := by decide +kernel

theorem terminalLeft_step4 : terminalLeft.stepOK 4 = true := by decide +kernel

theorem terminalLeft_step5 : terminalLeft.stepOK 5 = true := by decide +kernel

theorem terminalLeft_step6 : terminalLeft.stepOK 6 = true := by decide +kernel

theorem terminalLeft_step7 : terminalLeft.stepOK 7 = true := by decide +kernel

theorem terminalLeft_step8 : terminalLeft.stepOK 8 = true := by decide +kernel

theorem terminalLeft_step9 : terminalLeft.stepOK 9 = true := by decide +kernel

theorem terminalLeft_step10 : terminalLeft.stepOK 10 = true := by decide +kernel

theorem terminalLeft_step11 : terminalLeft.stepOK 11 = true := by decide +kernel

theorem terminalLeft_step12 : terminalLeft.stepOK 12 = true := by decide +kernel

theorem terminalLeft_step13 : terminalLeft.stepOK 13 = true := by decide +kernel

theorem terminalLeft_step14 : terminalLeft.stepOK 14 = true := by decide +kernel

theorem terminalLeft_step15 : terminalLeft.stepOK 15 = true := by decide +kernel

theorem terminalLeft_steps : ∀ d ∈ List.range' 1 15, terminalLeft.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [terminalLeft_step1, terminalLeft_step2, terminalLeft_step3, terminalLeft_step4, terminalLeft_step5, terminalLeft_step6, terminalLeft_step7, terminalLeft_step8, terminalLeft_step9, terminalLeft_step10, terminalLeft_step11, terminalLeft_step12, terminalLeft_step13, terminalLeft_step14, terminalLeft_step15]

end Erdos361.Certificates.LevBranches
