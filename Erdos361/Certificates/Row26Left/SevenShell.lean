module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives: SevenShell (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- The sevenfold shell with donor through the fourth window. -/
def sevenShell : Box where
  s0 := NQ.ofFrac 133 440
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 107 2000
  a1 := NQ.ofFrac 91 1650
  clip := []
  rate := SQ.ofNQ (NQ.ofFrac 11 12)
  slope := SQ.ofNQ (NQ.ofFrac 4 13)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 26))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 4 1))
  divisor := 4620
  hmax := 18
  stepped := true
  dropEight := false

theorem sevenShell_extra : sevenShell.extraOK = true := by decide +kernel

theorem sevenShell_step1 : sevenShell.stepOK 1 = true := by decide +kernel

theorem sevenShell_step2 : sevenShell.stepOK 2 = true := by decide +kernel

theorem sevenShell_step3 : sevenShell.stepOK 3 = true := by decide +kernel

theorem sevenShell_step4 : sevenShell.stepOK 4 = true := by decide +kernel

theorem sevenShell_step5 : sevenShell.stepOK 5 = true := by decide +kernel

theorem sevenShell_step6 : sevenShell.stepOK 6 = true := by decide +kernel

theorem sevenShell_step7 : sevenShell.stepOK 7 = true := by decide +kernel

theorem sevenShell_step8 : sevenShell.stepOK 8 = true := by decide +kernel

theorem sevenShell_step9 : sevenShell.stepOK 9 = true := by decide +kernel

theorem sevenShell_step10 : sevenShell.stepOK 10 = true := by decide +kernel

theorem sevenShell_step11 : sevenShell.stepOK 11 = true := by decide +kernel

theorem sevenShell_step12 : sevenShell.stepOK 12 = true := by decide +kernel

theorem sevenShell_step13 : sevenShell.stepOK 13 = true := by decide +kernel

theorem sevenShell_step14 : sevenShell.stepOK 14 = true := by decide +kernel

theorem sevenShell_step15 : sevenShell.stepOK 15 = true := by decide +kernel

theorem sevenShell_steps : ∀ d ∈ List.range' 1 15, sevenShell.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [sevenShell_step1, sevenShell_step2, sevenShell_step3, sevenShell_step4, sevenShell_step5, sevenShell_step6, sevenShell_step7, sevenShell_step8, sevenShell_step9, sevenShell_step10, sevenShell_step11, sevenShell_step12, sevenShell_step13, sevenShell_step14, sevenShell_step15]

end Erdos361.Certificates.LevBranches
