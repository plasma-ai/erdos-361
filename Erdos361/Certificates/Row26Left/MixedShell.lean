module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives: MixedShell (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- The mixed sixfold shell with zero trim. -/
def mixedShell : Box where
  s0 := NQ.ofFrac 133 440
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 421 10000
  a1 := NQ.ofFrac 1 23
  clip := [row (SQ.ofNQ (NQ.ofFrac 1 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 5 4))) (nat 0) (SQ.ofNQ (NQ.ofFrac 1 4))]
  rate := SQ.ofNQ (NQ.ofFrac 167 150)
  slope := SQ.ofNQ (NQ.ofFrac 4 13)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 26))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 5 1))
  divisor := 4620
  hmax := 23
  stepped := true
  dropEight := false

theorem mixedShell_extra : mixedShell.extraOK = true := by decide +kernel

theorem mixedShell_step1 : mixedShell.stepOK 1 = true := by decide +kernel

theorem mixedShell_step2 : mixedShell.stepOK 2 = true := by decide +kernel

theorem mixedShell_step3 : mixedShell.stepOK 3 = true := by decide +kernel

theorem mixedShell_step4 : mixedShell.stepOK 4 = true := by decide +kernel

theorem mixedShell_step5 : mixedShell.stepOK 5 = true := by decide +kernel

theorem mixedShell_step6 : mixedShell.stepOK 6 = true := by decide +kernel

theorem mixedShell_step7 : mixedShell.stepOK 7 = true := by decide +kernel

theorem mixedShell_step8 : mixedShell.stepOK 8 = true := by decide +kernel

theorem mixedShell_step9 : mixedShell.stepOK 9 = true := by decide +kernel

theorem mixedShell_step10 : mixedShell.stepOK 10 = true := by decide +kernel

theorem mixedShell_step11 : mixedShell.stepOK 11 = true := by decide +kernel

theorem mixedShell_step12 : mixedShell.stepOK 12 = true := by decide +kernel

theorem mixedShell_step13 : mixedShell.stepOK 13 = true := by decide +kernel

theorem mixedShell_step14 : mixedShell.stepOK 14 = true := by decide +kernel

theorem mixedShell_step15 : mixedShell.stepOK 15 = true := by decide +kernel

theorem mixedShell_steps : ∀ d ∈ List.range' 1 15, mixedShell.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [mixedShell_step1, mixedShell_step2, mixedShell_step3, mixedShell_step4, mixedShell_step5, mixedShell_step6, mixedShell_step7, mixedShell_step8, mixedShell_step9, mixedShell_step10, mixedShell_step11, mixedShell_step12, mixedShell_step13, mixedShell_step14, mixedShell_step15]

end Erdos361.Certificates.LevBranches
