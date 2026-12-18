module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives for the right short scales

The three five-window strips leave a donor through `s - 5a` containing twice its least
element. The mixed strip has nonnegative trim, so its benchmark absorbs that trim. Its donor
uses arities divisible by the step throughout. -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- The untrimmed five-window donor on a band of minimum scales. -/
def g27ShortFive (lo hi rate : NQ) : Box where
  s0 := NQ.ofFrac 7 23
  s1 := NQ.ofFrac 11 36
  a0 := lo
  a1 := hi
  clip := []
  rate := SQ.ofNQ rate
  slope := SQ.ofNQ (NQ.ofFrac 4 13)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 26))
  top0 := nat 0
  topS := nat 1
  topA := neg 5
  divisor := 4620
  hmax := 24
  stepped := false
  dropEight := false

/-- The first five-window strip uses the rate `1 + 4/25`. -/
def g27ShortEarly : Box :=
  g27ShortFive (NQ.ofFrac 1 25) (NQ.ofFrac 43 1050) (NQ.ofFrac 29 25)

/-- The second five-window strip uses the rate `1 + 3/20`. -/
def g27ShortMiddle : Box :=
  g27ShortFive (NQ.ofFrac 43 1050) (NQ.ofFrac 21 500) (NQ.ofFrac 23 20)

/-- The third five-window strip uses the rate `1 + 37/250`. -/
def g27ShortLate : Box :=
  g27ShortFive (NQ.ofFrac 21 500) (NQ.ofFrac 43 1000) (NQ.ofFrac 287 250)

/-- The mixed strip is clipped to the nonnegative-trim side. -/
def g27ShortMixed : Box where
  s0 := NQ.ofFrac 7 23
  s1 := NQ.ofFrac 11 36
  a0 := NQ.ofFrac 43 1000
  a1 := NQ.ofFrac 2 45
  clip := [row (neg 1) (nat 0) (SQ.ofNQ (NQ.ofFrac 5 4)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 1 4)))]
  rate := SQ.negate (SQ.ofNQ (NQ.ofFrac 73 500))
  slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 9 13))
  intercept := SQ.ofNQ (NQ.ofFrac 11 52)
  top0 := nat 0
  topS := nat 1
  topA := neg 5
  divisor := 4620
  hmax := 23
  stepped := true
  dropEight := false

theorem g27ShortEarly_extra : g27ShortEarly.extraOK = true := by decide +kernel

private theorem g27ShortEarly_step1 : g27ShortEarly.stepOK 1 = true := by decide +kernel

private theorem g27ShortEarly_step2 : g27ShortEarly.stepOK 2 = true := by decide +kernel

private theorem g27ShortEarly_step3 : g27ShortEarly.stepOK 3 = true := by decide +kernel

private theorem g27ShortEarly_step4 : g27ShortEarly.stepOK 4 = true := by decide +kernel

private theorem g27ShortEarly_step5 : g27ShortEarly.stepOK 5 = true := by decide +kernel

private theorem g27ShortEarly_step6 : g27ShortEarly.stepOK 6 = true := by decide +kernel

private theorem g27ShortEarly_step7 : g27ShortEarly.stepOK 7 = true := by decide +kernel

private theorem g27ShortEarly_step8 : g27ShortEarly.stepOK 8 = true := by decide +kernel

private theorem g27ShortEarly_step9 : g27ShortEarly.stepOK 9 = true := by decide +kernel

private theorem g27ShortEarly_step10 : g27ShortEarly.stepOK 10 = true := by decide +kernel

private theorem g27ShortEarly_step11 : g27ShortEarly.stepOK 11 = true := by decide +kernel

private theorem g27ShortEarly_step12 : g27ShortEarly.stepOK 12 = true := by decide +kernel

private theorem g27ShortEarly_step13 : g27ShortEarly.stepOK 13 = true := by decide +kernel

private theorem g27ShortEarly_step14 : g27ShortEarly.stepOK 14 = true := by decide +kernel

private theorem g27ShortEarly_step15 : g27ShortEarly.stepOK 15 = true := by decide +kernel

theorem g27ShortEarly_steps : ∀ d ∈ List.range' 1 15, g27ShortEarly.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [g27ShortEarly_step1, g27ShortEarly_step2, g27ShortEarly_step3,
    g27ShortEarly_step4, g27ShortEarly_step5, g27ShortEarly_step6,
    g27ShortEarly_step7, g27ShortEarly_step8, g27ShortEarly_step9,
    g27ShortEarly_step10, g27ShortEarly_step11, g27ShortEarly_step12,
    g27ShortEarly_step13, g27ShortEarly_step14, g27ShortEarly_step15]

theorem g27ShortMiddle_extra : g27ShortMiddle.extraOK = true := by decide +kernel

private theorem g27ShortMiddle_step1 : g27ShortMiddle.stepOK 1 = true := by decide +kernel

private theorem g27ShortMiddle_step2 : g27ShortMiddle.stepOK 2 = true := by decide +kernel

private theorem g27ShortMiddle_step3 : g27ShortMiddle.stepOK 3 = true := by decide +kernel

private theorem g27ShortMiddle_step4 : g27ShortMiddle.stepOK 4 = true := by decide +kernel

private theorem g27ShortMiddle_step5 : g27ShortMiddle.stepOK 5 = true := by decide +kernel

private theorem g27ShortMiddle_step6 : g27ShortMiddle.stepOK 6 = true := by decide +kernel

private theorem g27ShortMiddle_step7 : g27ShortMiddle.stepOK 7 = true := by decide +kernel

private theorem g27ShortMiddle_step8 : g27ShortMiddle.stepOK 8 = true := by decide +kernel

private theorem g27ShortMiddle_step9 : g27ShortMiddle.stepOK 9 = true := by decide +kernel

private theorem g27ShortMiddle_step10 : g27ShortMiddle.stepOK 10 = true := by decide +kernel

private theorem g27ShortMiddle_step11 : g27ShortMiddle.stepOK 11 = true := by decide +kernel

private theorem g27ShortMiddle_step12 : g27ShortMiddle.stepOK 12 = true := by decide +kernel

private theorem g27ShortMiddle_step13 : g27ShortMiddle.stepOK 13 = true := by decide +kernel

private theorem g27ShortMiddle_step14 : g27ShortMiddle.stepOK 14 = true := by decide +kernel

private theorem g27ShortMiddle_step15 : g27ShortMiddle.stepOK 15 = true := by decide +kernel

theorem g27ShortMiddle_steps : ∀ d ∈ List.range' 1 15, g27ShortMiddle.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [g27ShortMiddle_step1, g27ShortMiddle_step2, g27ShortMiddle_step3,
    g27ShortMiddle_step4, g27ShortMiddle_step5, g27ShortMiddle_step6,
    g27ShortMiddle_step7, g27ShortMiddle_step8, g27ShortMiddle_step9,
    g27ShortMiddle_step10, g27ShortMiddle_step11, g27ShortMiddle_step12,
    g27ShortMiddle_step13, g27ShortMiddle_step14, g27ShortMiddle_step15]

theorem g27ShortLate_extra : g27ShortLate.extraOK = true := by decide +kernel

private theorem g27ShortLate_step1 : g27ShortLate.stepOK 1 = true := by decide +kernel

private theorem g27ShortLate_step2 : g27ShortLate.stepOK 2 = true := by decide +kernel

private theorem g27ShortLate_step3 : g27ShortLate.stepOK 3 = true := by decide +kernel

private theorem g27ShortLate_step4 : g27ShortLate.stepOK 4 = true := by decide +kernel

private theorem g27ShortLate_step5 : g27ShortLate.stepOK 5 = true := by decide +kernel

private theorem g27ShortLate_step6 : g27ShortLate.stepOK 6 = true := by decide +kernel

private theorem g27ShortLate_step7 : g27ShortLate.stepOK 7 = true := by decide +kernel

private theorem g27ShortLate_step8 : g27ShortLate.stepOK 8 = true := by decide +kernel

private theorem g27ShortLate_step9 : g27ShortLate.stepOK 9 = true := by decide +kernel

private theorem g27ShortLate_step10 : g27ShortLate.stepOK 10 = true := by decide +kernel

private theorem g27ShortLate_step11 : g27ShortLate.stepOK 11 = true := by decide +kernel

private theorem g27ShortLate_step12 : g27ShortLate.stepOK 12 = true := by decide +kernel

private theorem g27ShortLate_step13 : g27ShortLate.stepOK 13 = true := by decide +kernel

private theorem g27ShortLate_step14 : g27ShortLate.stepOK 14 = true := by decide +kernel

private theorem g27ShortLate_step15 : g27ShortLate.stepOK 15 = true := by decide +kernel

theorem g27ShortLate_steps : ∀ d ∈ List.range' 1 15, g27ShortLate.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [g27ShortLate_step1, g27ShortLate_step2, g27ShortLate_step3,
    g27ShortLate_step4, g27ShortLate_step5, g27ShortLate_step6,
    g27ShortLate_step7, g27ShortLate_step8, g27ShortLate_step9,
    g27ShortLate_step10, g27ShortLate_step11, g27ShortLate_step12,
    g27ShortLate_step13, g27ShortLate_step14, g27ShortLate_step15]

theorem g27ShortMixed_extra : g27ShortMixed.extraOK = true := by decide +kernel

private theorem g27ShortMixed_step1 : g27ShortMixed.stepOK 1 = true := by decide +kernel

private theorem g27ShortMixed_step2 : g27ShortMixed.stepOK 2 = true := by decide +kernel

private theorem g27ShortMixed_step3 : g27ShortMixed.stepOK 3 = true := by decide +kernel

private theorem g27ShortMixed_step4 : g27ShortMixed.stepOK 4 = true := by decide +kernel

private theorem g27ShortMixed_step5 : g27ShortMixed.stepOK 5 = true := by decide +kernel

private theorem g27ShortMixed_step6 : g27ShortMixed.stepOK 6 = true := by decide +kernel

private theorem g27ShortMixed_step7 : g27ShortMixed.stepOK 7 = true := by decide +kernel

private theorem g27ShortMixed_step8 : g27ShortMixed.stepOK 8 = true := by decide +kernel

private theorem g27ShortMixed_step9 : g27ShortMixed.stepOK 9 = true := by decide +kernel

private theorem g27ShortMixed_step10 : g27ShortMixed.stepOK 10 = true := by decide +kernel

private theorem g27ShortMixed_step11 : g27ShortMixed.stepOK 11 = true := by decide +kernel

private theorem g27ShortMixed_step12 : g27ShortMixed.stepOK 12 = true := by decide +kernel

private theorem g27ShortMixed_step13 : g27ShortMixed.stepOK 13 = true := by decide +kernel

private theorem g27ShortMixed_step14 : g27ShortMixed.stepOK 14 = true := by decide +kernel

private theorem g27ShortMixed_step15 : g27ShortMixed.stepOK 15 = true := by decide +kernel

theorem g27ShortMixed_steps : ∀ d ∈ List.range' 1 15, g27ShortMixed.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [g27ShortMixed_step1, g27ShortMixed_step2, g27ShortMixed_step3,
    g27ShortMixed_step4, g27ShortMixed_step5, g27ShortMixed_step6,
    g27ShortMixed_step7, g27ShortMixed_step8, g27ShortMixed_step9,
    g27ShortMixed_step10, g27ShortMixed_step11, g27ShortMixed_step12,
    g27ShortMixed_step13, g27ShortMixed_step14, g27ShortMixed_step15]

end Erdos361.Certificates.LevBranches
