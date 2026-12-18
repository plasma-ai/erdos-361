module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives: SixShell (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- The sixfold shell with donor through the fourth window. -/
def sixShell : Box where
  s0 := NQ.ofFrac 133 440
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 1 23
  a1 := NQ.ofFrac 107 2000
  clip := []
  rate := SQ.ofNQ (NQ.ofFrac 41 44)
  slope := SQ.ofNQ (NQ.ofFrac 4 13)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 26))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 4 1))
  divisor := 4620
  hmax := 23
  stepped := true
  dropEight := false

theorem sixShell_extra : sixShell.extraOK = true := by decide +kernel

theorem sixShell_step1 : sixShell.stepOK 1 = true := by decide +kernel

theorem sixShell_step2 : sixShell.stepOK 2 = true := by decide +kernel

theorem sixShell_step3 : sixShell.stepOK 3 = true := by decide +kernel

theorem sixShell_step4 : sixShell.stepOK 4 = true := by decide +kernel

theorem sixShell_step5 : sixShell.stepOK 5 = true := by decide +kernel

theorem sixShell_step6 : sixShell.stepOK 6 = true := by decide +kernel

theorem sixShell_step7 : sixShell.stepOK 7 = true := by decide +kernel

theorem sixShell_step8 : sixShell.stepOK 8 = true := by decide +kernel

theorem sixShell_step9 : sixShell.stepOK 9 = true := by decide +kernel

theorem sixShell_step10 : sixShell.stepOK 10 = true := by decide +kernel

theorem sixShell_step11 : sixShell.stepOK 11 = true := by decide +kernel

theorem sixShell_step12 : sixShell.stepOK 12 = true := by decide +kernel

theorem sixShell_step13 : sixShell.stepOK 13 = true := by decide +kernel

theorem sixShell_step14 : sixShell.stepOK 14 = true := by decide +kernel

theorem sixShell_step15 : sixShell.stepOK 15 = true := by decide +kernel

theorem sixShell_steps : ∀ d ∈ List.range' 1 15, sixShell.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [sixShell_step1, sixShell_step2, sixShell_step3, sixShell_step4, sixShell_step5, sixShell_step6, sixShell_step7, sixShell_step8, sixShell_step9, sixShell_step10, sixShell_step11, sixShell_step12, sixShell_step13, sixShell_step14, sixShell_step15]

end Erdos361.Certificates.LevBranches
