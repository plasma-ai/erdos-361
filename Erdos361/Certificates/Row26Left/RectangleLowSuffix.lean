module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives: RectangleLowSuffix (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- The common Lev suffix of the first-band rectangles. -/
def rectangleLowSuffix : Box where
  s0 := NQ.ofFrac 133 440
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 31353 1144000
  a1 := NQ.ofFrac 47369 1716000
  clip := []
  rate := SQ.ofNQ (NQ.ofFrac 0 1)
  slope := SQ.ofNQ (NQ.ofFrac 0 1)
  intercept := SQ.ofNQ (NQ.ofFrac 3823 10296000)
  top0 := SQ.ofNQ (NQ.ofFrac 6139 20240)
  topS := SQ.ofNQ (NQ.ofFrac 0 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 10 1))
  divisor := 4620
  hmax := 36
  stepped := true
  dropEight := false

theorem rectangleLowSuffix_extra : rectangleLowSuffix.extraOK = true := by decide +kernel

theorem rectangleLowSuffix_step1 : rectangleLowSuffix.stepOK 1 = true := by decide +kernel

theorem rectangleLowSuffix_step2 : rectangleLowSuffix.stepOK 2 = true := by decide +kernel

theorem rectangleLowSuffix_step3 : rectangleLowSuffix.stepOK 3 = true := by decide +kernel

theorem rectangleLowSuffix_step4 : rectangleLowSuffix.stepOK 4 = true := by decide +kernel

theorem rectangleLowSuffix_step5 : rectangleLowSuffix.stepOK 5 = true := by decide +kernel

theorem rectangleLowSuffix_step6 : rectangleLowSuffix.stepOK 6 = true := by decide +kernel

theorem rectangleLowSuffix_step7 : rectangleLowSuffix.stepOK 7 = true := by decide +kernel

theorem rectangleLowSuffix_step8 : rectangleLowSuffix.stepOK 8 = true := by decide +kernel

theorem rectangleLowSuffix_step9 : rectangleLowSuffix.stepOK 9 = true := by decide +kernel

theorem rectangleLowSuffix_step10 : rectangleLowSuffix.stepOK 10 = true := by decide +kernel

theorem rectangleLowSuffix_step11 : rectangleLowSuffix.stepOK 11 = true := by decide +kernel

theorem rectangleLowSuffix_step12 : rectangleLowSuffix.stepOK 12 = true := by decide +kernel

theorem rectangleLowSuffix_step13 : rectangleLowSuffix.stepOK 13 = true := by decide +kernel

theorem rectangleLowSuffix_step14 : rectangleLowSuffix.stepOK 14 = true := by decide +kernel

theorem rectangleLowSuffix_step15 : rectangleLowSuffix.stepOK 15 = true := by decide +kernel

theorem rectangleLowSuffix_steps : ∀ d ∈ List.range' 1 15, rectangleLowSuffix.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [rectangleLowSuffix_step1, rectangleLowSuffix_step2, rectangleLowSuffix_step3, rectangleLowSuffix_step4, rectangleLowSuffix_step5, rectangleLowSuffix_step6, rectangleLowSuffix_step7, rectangleLowSuffix_step8, rectangleLowSuffix_step9, rectangleLowSuffix_step10, rectangleLowSuffix_step11, rectangleLowSuffix_step12, rectangleLowSuffix_step13, rectangleLowSuffix_step14, rectangleLowSuffix_step15]

end Erdos361.Certificates.LevBranches
