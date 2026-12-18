module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives: FiveWindow (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- The five-window intermediate strip. -/
def fiveWindow : Box where
  s0 := NQ.ofFrac 133 440
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 1 25
  a1 := NQ.ofFrac 421 10000
  clip := []
  rate := SQ.ofNQ (NQ.ofFrac 287 250)
  slope := SQ.ofNQ (NQ.ofFrac 4 13)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 26))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 5 1))
  divisor := 4620
  hmax := 25
  stepped := false
  dropEight := false

theorem fiveWindow_extra : fiveWindow.extraOK = true := by decide +kernel

theorem fiveWindow_step1 : fiveWindow.stepOK 1 = true := by decide +kernel

theorem fiveWindow_step2 : fiveWindow.stepOK 2 = true := by decide +kernel

theorem fiveWindow_step3 : fiveWindow.stepOK 3 = true := by decide +kernel

theorem fiveWindow_step4 : fiveWindow.stepOK 4 = true := by decide +kernel

theorem fiveWindow_step5 : fiveWindow.stepOK 5 = true := by decide +kernel

theorem fiveWindow_step6 : fiveWindow.stepOK 6 = true := by decide +kernel

theorem fiveWindow_step7 : fiveWindow.stepOK 7 = true := by decide +kernel

theorem fiveWindow_step8 : fiveWindow.stepOK 8 = true := by decide +kernel

theorem fiveWindow_step9 : fiveWindow.stepOK 9 = true := by decide +kernel

theorem fiveWindow_step10 : fiveWindow.stepOK 10 = true := by decide +kernel

theorem fiveWindow_step11 : fiveWindow.stepOK 11 = true := by decide +kernel

theorem fiveWindow_step12 : fiveWindow.stepOK 12 = true := by decide +kernel

theorem fiveWindow_step13 : fiveWindow.stepOK 13 = true := by decide +kernel

theorem fiveWindow_step14 : fiveWindow.stepOK 14 = true := by decide +kernel

theorem fiveWindow_step15 : fiveWindow.stepOK 15 = true := by decide +kernel

theorem fiveWindow_steps : ∀ d ∈ List.range' 1 15, fiveWindow.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [fiveWindow_step1, fiveWindow_step2, fiveWindow_step3, fiveWindow_step4, fiveWindow_step5, fiveWindow_step6, fiveWindow_step7, fiveWindow_step8, fiveWindow_step9, fiveWindow_step10, fiveWindow_step11, fiveWindow_step12, fiveWindow_step13, fiveWindow_step14, fiveWindow_step15]

end Erdos361.Certificates.LevBranches
