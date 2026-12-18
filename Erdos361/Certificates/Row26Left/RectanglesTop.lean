module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives: RectanglesTop (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- The fourth-window sevenfold bound at the top of the rectangles. -/
def rectanglesTop : Box where
  s0 := NQ.ofFrac 133 440
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 39 1000
  a1 := NQ.ofFrac 1 25
  clip := []
  rate := SQ.ofNQ (NQ.ofFrac 29 25)
  slope := SQ.ofNQ (NQ.ofFrac 4 13)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 26))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 5 1))
  divisor := 4620
  hmax := 25
  stepped := false
  dropEight := false

theorem rectanglesTop_extra : rectanglesTop.extraOK = true := by decide +kernel

theorem rectanglesTop_step1 : rectanglesTop.stepOK 1 = true := by decide +kernel

theorem rectanglesTop_step2 : rectanglesTop.stepOK 2 = true := by decide +kernel

theorem rectanglesTop_step3 : rectanglesTop.stepOK 3 = true := by decide +kernel

theorem rectanglesTop_step4 : rectanglesTop.stepOK 4 = true := by decide +kernel

theorem rectanglesTop_step5 : rectanglesTop.stepOK 5 = true := by decide +kernel

theorem rectanglesTop_step6 : rectanglesTop.stepOK 6 = true := by decide +kernel

theorem rectanglesTop_step7 : rectanglesTop.stepOK 7 = true := by decide +kernel

theorem rectanglesTop_step8 : rectanglesTop.stepOK 8 = true := by decide +kernel

theorem rectanglesTop_step9 : rectanglesTop.stepOK 9 = true := by decide +kernel

theorem rectanglesTop_step10 : rectanglesTop.stepOK 10 = true := by decide +kernel

theorem rectanglesTop_step11 : rectanglesTop.stepOK 11 = true := by decide +kernel

theorem rectanglesTop_step12 : rectanglesTop.stepOK 12 = true := by decide +kernel

theorem rectanglesTop_step13 : rectanglesTop.stepOK 13 = true := by decide +kernel

theorem rectanglesTop_step14 : rectanglesTop.stepOK 14 = true := by decide +kernel

theorem rectanglesTop_step15 : rectanglesTop.stepOK 15 = true := by decide +kernel

theorem rectanglesTop_steps : ∀ d ∈ List.range' 1 15, rectanglesTop.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [rectanglesTop_step1, rectanglesTop_step2, rectanglesTop_step3, rectanglesTop_step4, rectanglesTop_step5, rectanglesTop_step6, rectanglesTop_step7, rectanglesTop_step8, rectanglesTop_step9, rectanglesTop_step10, rectanglesTop_step11, rectanglesTop_step12, rectanglesTop_step13, rectanglesTop_step14, rectanglesTop_step15]

end Erdos361.Certificates.LevBranches
