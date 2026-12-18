module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives: MixedTrim (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- The mixed sixfold shell with positive trim. -/
def mixedTrim : Box where
  s0 := NQ.ofFrac 133 440
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 421 10000
  a1 := NQ.ofFrac 1 23
  clip := [row (SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))) (nat 0) (SQ.ofNQ (NQ.ofFrac 5 4)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 1 4)))]
  rate := SQ.negate (SQ.ofNQ (NQ.ofFrac 41 300))
  slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 9 13))
  intercept := SQ.ofNQ (NQ.ofFrac 11 52)
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 5 1))
  divisor := 4620
  hmax := 23
  stepped := true
  dropEight := false

theorem mixedTrim_extra : mixedTrim.extraOK = true := by decide +kernel

theorem mixedTrim_step1 : mixedTrim.stepOK 1 = true := by decide +kernel

theorem mixedTrim_step2 : mixedTrim.stepOK 2 = true := by decide +kernel

theorem mixedTrim_step3 : mixedTrim.stepOK 3 = true := by decide +kernel

theorem mixedTrim_step4 : mixedTrim.stepOK 4 = true := by decide +kernel

theorem mixedTrim_step5 : mixedTrim.stepOK 5 = true := by decide +kernel

theorem mixedTrim_step6 : mixedTrim.stepOK 6 = true := by decide +kernel

theorem mixedTrim_step7 : mixedTrim.stepOK 7 = true := by decide +kernel

theorem mixedTrim_step8 : mixedTrim.stepOK 8 = true := by decide +kernel

theorem mixedTrim_step9 : mixedTrim.stepOK 9 = true := by decide +kernel

theorem mixedTrim_step10 : mixedTrim.stepOK 10 = true := by decide +kernel

theorem mixedTrim_step11 : mixedTrim.stepOK 11 = true := by decide +kernel

theorem mixedTrim_step12 : mixedTrim.stepOK 12 = true := by decide +kernel

theorem mixedTrim_step13 : mixedTrim.stepOK 13 = true := by decide +kernel

theorem mixedTrim_step14 : mixedTrim.stepOK 14 = true := by decide +kernel

theorem mixedTrim_step15 : mixedTrim.stepOK 15 = true := by decide +kernel

theorem mixedTrim_steps : ∀ d ∈ List.range' 1 15, mixedTrim.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [mixedTrim_step1, mixedTrim_step2, mixedTrim_step3, mixedTrim_step4, mixedTrim_step5, mixedTrim_step6, mixedTrim_step7, mixedTrim_step8, mixedTrim_step9, mixedTrim_step10, mixedTrim_step11, mixedTrim_step12, mixedTrim_step13, mixedTrim_step14, mixedTrim_step15]

end Erdos361.Certificates.LevBranches
