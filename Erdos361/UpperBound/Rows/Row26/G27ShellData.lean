module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev branches for the order-thirteen shell and growth

The strict excess row is checked by exact elimination on every translated Lev branch. The
checker derives the branch rows from the boxes. -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- The diverging-order growth comparison on multiples of 4620. -/
def g27Growth : Box where
  s0 := NQ.ofFrac 7 23
  s1 := NQ.ofFrac 11 36
  a0 := NQ.ofFrac 59 1050
  a1 := NQ.ofFrac 623 10000
  clip := []
  rate := SQ.ofNQ (NQ.ofFrac 7 8)
  slope := SQ.ofNQ (NQ.ofFrac 4 13)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 26))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 4 1))
  divisor := 4620
  hmax := 17
  stepped := true
  dropEight := false

theorem g27Growth_extra : g27Growth.extraOK = true := by decide +kernel

theorem g27Growth_step1 : g27Growth.stepOK 1 = true := by decide +kernel

theorem g27Growth_step2 : g27Growth.stepOK 2 = true := by decide +kernel

theorem g27Growth_step3 : g27Growth.stepOK 3 = true := by decide +kernel

theorem g27Growth_step4 : g27Growth.stepOK 4 = true := by decide +kernel

theorem g27Growth_step5 : g27Growth.stepOK 5 = true := by decide +kernel

theorem g27Growth_step6 : g27Growth.stepOK 6 = true := by decide +kernel

theorem g27Growth_step7 : g27Growth.stepOK 7 = true := by decide +kernel

theorem g27Growth_step8 : g27Growth.stepOK 8 = true := by decide +kernel

theorem g27Growth_step9 : g27Growth.stepOK 9 = true := by decide +kernel

theorem g27Growth_step10 : g27Growth.stepOK 10 = true := by decide +kernel

theorem g27Growth_step11 : g27Growth.stepOK 11 = true := by decide +kernel

theorem g27Growth_step12 : g27Growth.stepOK 12 = true := by decide +kernel

theorem g27Growth_step13 : g27Growth.stepOK 13 = true := by decide +kernel

theorem g27Growth_step14 : g27Growth.stepOK 14 = true := by decide +kernel

theorem g27Growth_step15 : g27Growth.stepOK 15 = true := by decide +kernel

theorem g27Growth_steps : ∀ d ∈ List.range' 1 15, g27Growth.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [g27Growth_step1, g27Growth_step2, g27Growth_step3,
    g27Growth_step4, g27Growth_step5, g27Growth_step6,
    g27Growth_step7, g27Growth_step8, g27Growth_step9,
    g27Growth_step10, g27Growth_step11, g27Growth_step12,
    g27Growth_step13, g27Growth_step14, g27Growth_step15]


/-- The sixfold shell with all arities compatible. -/
def g27SixUnit : Box where
  s0 := NQ.ofFrac 7 23
  s1 := NQ.ofFrac 11 36
  a0 := NQ.ofFrac 1 23
  a1 := NQ.ofFrac 107 2000
  clip := [row (SQ.ofNQ (NQ.ofFrac 6 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 19 1))) (nat 0)
      (SQ.ofNQ (NQ.ofFrac 1 1)),
    row (SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))) (nat 0) (SQ.ofNQ (NQ.ofFrac 6 1)) (nat 0)
      (SQ.ofNQ (NQ.ofFrac 0 1))]
  rate := SQ.ofNQ (NQ.ofFrac 41 44)
  slope := SQ.ofNQ (NQ.ofFrac 4 13)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 26))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 4 1))
  divisor := 4620
  hmax := 23
  stepped := false
  dropEight := false

theorem g27SixUnit_extra : g27SixUnit.extraOK = true := by decide +kernel

theorem g27SixUnit_step1 : g27SixUnit.stepOK 1 = true := by decide +kernel

theorem g27SixUnit_step2 : g27SixUnit.stepOK 2 = true := by decide +kernel

theorem g27SixUnit_step3 : g27SixUnit.stepOK 3 = true := by decide +kernel

theorem g27SixUnit_step4 : g27SixUnit.stepOK 4 = true := by decide +kernel

theorem g27SixUnit_step5 : g27SixUnit.stepOK 5 = true := by decide +kernel

theorem g27SixUnit_step6 : g27SixUnit.stepOK 6 = true := by decide +kernel

theorem g27SixUnit_step7 : g27SixUnit.stepOK 7 = true := by decide +kernel

theorem g27SixUnit_step8 : g27SixUnit.stepOK 8 = true := by decide +kernel

theorem g27SixUnit_step9 : g27SixUnit.stepOK 9 = true := by decide +kernel

theorem g27SixUnit_step10 : g27SixUnit.stepOK 10 = true := by decide +kernel

theorem g27SixUnit_step11 : g27SixUnit.stepOK 11 = true := by decide +kernel

theorem g27SixUnit_step12 : g27SixUnit.stepOK 12 = true := by decide +kernel

theorem g27SixUnit_step13 : g27SixUnit.stepOK 13 = true := by decide +kernel

theorem g27SixUnit_step14 : g27SixUnit.stepOK 14 = true := by decide +kernel

theorem g27SixUnit_step15 : g27SixUnit.stepOK 15 = true := by decide +kernel

theorem g27SixUnit_steps : ∀ d ∈ List.range' 1 15, g27SixUnit.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [g27SixUnit_step1, g27SixUnit_step2, g27SixUnit_step3,
    g27SixUnit_step4, g27SixUnit_step5, g27SixUnit_step6,
    g27SixUnit_step7, g27SixUnit_step8, g27SixUnit_step9,
    g27SixUnit_step10, g27SixUnit_step11, g27SixUnit_step12,
    g27SixUnit_step13, g27SixUnit_step14, g27SixUnit_step15]


/-- The sixfold shell with only multiples of the difference step compatible. -/
def g27SixStepped : Box where
  s0 := NQ.ofFrac 7 23
  s1 := NQ.ofFrac 11 36
  a0 := NQ.ofFrac 1 23
  a1 := NQ.ofFrac 107 2000
  clip := [row (SQ.ofNQ (NQ.ofFrac 6 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 19 1))) (nat 0)
      (SQ.ofNQ (NQ.ofFrac 1 1)),
    row (SQ.ofNQ (NQ.ofFrac 1 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 6 1))) (nat 0)
      (SQ.ofNQ (NQ.ofFrac 0 1))]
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

theorem g27SixStepped_extra : g27SixStepped.extraOK = true := by decide +kernel

theorem g27SixStepped_step1 : g27SixStepped.stepOK 1 = true := by decide +kernel

theorem g27SixStepped_step2 : g27SixStepped.stepOK 2 = true := by decide +kernel

theorem g27SixStepped_step3 : g27SixStepped.stepOK 3 = true := by decide +kernel

theorem g27SixStepped_step4 : g27SixStepped.stepOK 4 = true := by decide +kernel

theorem g27SixStepped_step5 : g27SixStepped.stepOK 5 = true := by decide +kernel

theorem g27SixStepped_step6 : g27SixStepped.stepOK 6 = true := by decide +kernel

theorem g27SixStepped_step7 : g27SixStepped.stepOK 7 = true := by decide +kernel

theorem g27SixStepped_step8 : g27SixStepped.stepOK 8 = true := by decide +kernel

theorem g27SixStepped_step9 : g27SixStepped.stepOK 9 = true := by decide +kernel

theorem g27SixStepped_step10 : g27SixStepped.stepOK 10 = true := by decide +kernel

theorem g27SixStepped_step11 : g27SixStepped.stepOK 11 = true := by decide +kernel

theorem g27SixStepped_step12 : g27SixStepped.stepOK 12 = true := by decide +kernel

theorem g27SixStepped_step13 : g27SixStepped.stepOK 13 = true := by decide +kernel

theorem g27SixStepped_step14 : g27SixStepped.stepOK 14 = true := by decide +kernel

theorem g27SixStepped_step15 : g27SixStepped.stepOK 15 = true := by decide +kernel

theorem g27SixStepped_steps : ∀ d ∈ List.range' 1 15, g27SixStepped.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [g27SixStepped_step1, g27SixStepped_step2, g27SixStepped_step3,
    g27SixStepped_step4, g27SixStepped_step5, g27SixStepped_step6,
    g27SixStepped_step7, g27SixStepped_step8, g27SixStepped_step9,
    g27SixStepped_step10, g27SixStepped_step11, g27SixStepped_step12,
    g27SixStepped_step13, g27SixStepped_step14, g27SixStepped_step15]


/-- The sevenfold shell with all arities compatible. -/
def g27SevenUnit : Box where
  s0 := NQ.ofFrac 7 23
  s1 := NQ.ofFrac 11 36
  a0 := NQ.ofFrac 107 2000
  a1 := NQ.ofFrac 59 1050
  clip := [row (SQ.ofNQ (NQ.ofFrac 7 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 22 1))) (nat 0)
      (SQ.ofNQ (NQ.ofFrac 1 1)),
    row (SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))) (nat 0) (SQ.ofNQ (NQ.ofFrac 6 1)) (nat 0)
      (SQ.ofNQ (NQ.ofFrac 0 1))]
  rate := SQ.ofNQ (NQ.ofFrac 91 100)
  slope := SQ.ofNQ (NQ.ofFrac 4 13)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 26))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 4 1))
  divisor := 4620
  hmax := 18
  stepped := false
  dropEight := false

theorem g27SevenUnit_extra : g27SevenUnit.extraOK = true := by decide +kernel

theorem g27SevenUnit_step1 : g27SevenUnit.stepOK 1 = true := by decide +kernel

theorem g27SevenUnit_step2 : g27SevenUnit.stepOK 2 = true := by decide +kernel

theorem g27SevenUnit_step3 : g27SevenUnit.stepOK 3 = true := by decide +kernel

theorem g27SevenUnit_step4 : g27SevenUnit.stepOK 4 = true := by decide +kernel

theorem g27SevenUnit_step5 : g27SevenUnit.stepOK 5 = true := by decide +kernel

theorem g27SevenUnit_step6 : g27SevenUnit.stepOK 6 = true := by decide +kernel

theorem g27SevenUnit_step7 : g27SevenUnit.stepOK 7 = true := by decide +kernel

theorem g27SevenUnit_step8 : g27SevenUnit.stepOK 8 = true := by decide +kernel

theorem g27SevenUnit_step9 : g27SevenUnit.stepOK 9 = true := by decide +kernel

theorem g27SevenUnit_step10 : g27SevenUnit.stepOK 10 = true := by decide +kernel

theorem g27SevenUnit_step11 : g27SevenUnit.stepOK 11 = true := by decide +kernel

theorem g27SevenUnit_step12 : g27SevenUnit.stepOK 12 = true := by decide +kernel

theorem g27SevenUnit_step13 : g27SevenUnit.stepOK 13 = true := by decide +kernel

theorem g27SevenUnit_step14 : g27SevenUnit.stepOK 14 = true := by decide +kernel

theorem g27SevenUnit_step15 : g27SevenUnit.stepOK 15 = true := by decide +kernel

theorem g27SevenUnit_steps : ∀ d ∈ List.range' 1 15, g27SevenUnit.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [g27SevenUnit_step1, g27SevenUnit_step2, g27SevenUnit_step3,
    g27SevenUnit_step4, g27SevenUnit_step5, g27SevenUnit_step6,
    g27SevenUnit_step7, g27SevenUnit_step8, g27SevenUnit_step9,
    g27SevenUnit_step10, g27SevenUnit_step11, g27SevenUnit_step12,
    g27SevenUnit_step13, g27SevenUnit_step14, g27SevenUnit_step15]


/-- The sevenfold shell with only multiples of the difference step compatible. -/
def g27SevenStepped : Box where
  s0 := NQ.ofFrac 7 23
  s1 := NQ.ofFrac 11 36
  a0 := NQ.ofFrac 107 2000
  a1 := NQ.ofFrac 59 1050
  clip := [row (SQ.ofNQ (NQ.ofFrac 7 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 22 1))) (nat 0)
      (SQ.ofNQ (NQ.ofFrac 1 1)),
    row (SQ.ofNQ (NQ.ofFrac 1 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 6 1))) (nat 0)
      (SQ.ofNQ (NQ.ofFrac 0 1))]
  rate := SQ.ofNQ (NQ.ofFrac 91 100)
  slope := SQ.ofNQ (NQ.ofFrac 4 13)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 26))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 4 1))
  divisor := 4620
  hmax := 18
  stepped := true
  dropEight := false

theorem g27SevenStepped_extra : g27SevenStepped.extraOK = true := by decide +kernel

theorem g27SevenStepped_step1 : g27SevenStepped.stepOK 1 = true := by decide +kernel

theorem g27SevenStepped_step2 : g27SevenStepped.stepOK 2 = true := by decide +kernel

theorem g27SevenStepped_step3 : g27SevenStepped.stepOK 3 = true := by decide +kernel

theorem g27SevenStepped_step4 : g27SevenStepped.stepOK 4 = true := by decide +kernel

theorem g27SevenStepped_step5 : g27SevenStepped.stepOK 5 = true := by decide +kernel

theorem g27SevenStepped_step6 : g27SevenStepped.stepOK 6 = true := by decide +kernel

theorem g27SevenStepped_step7 : g27SevenStepped.stepOK 7 = true := by decide +kernel

theorem g27SevenStepped_step8 : g27SevenStepped.stepOK 8 = true := by decide +kernel

theorem g27SevenStepped_step9 : g27SevenStepped.stepOK 9 = true := by decide +kernel

theorem g27SevenStepped_step10 : g27SevenStepped.stepOK 10 = true := by decide +kernel

theorem g27SevenStepped_step11 : g27SevenStepped.stepOK 11 = true := by decide +kernel

theorem g27SevenStepped_step12 : g27SevenStepped.stepOK 12 = true := by decide +kernel

theorem g27SevenStepped_step13 : g27SevenStepped.stepOK 13 = true := by decide +kernel

theorem g27SevenStepped_step14 : g27SevenStepped.stepOK 14 = true := by decide +kernel

theorem g27SevenStepped_step15 : g27SevenStepped.stepOK 15 = true := by decide +kernel

theorem g27SevenStepped_steps : ∀ d ∈ List.range' 1 15, g27SevenStepped.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [g27SevenStepped_step1, g27SevenStepped_step2, g27SevenStepped_step3,
    g27SevenStepped_step4, g27SevenStepped_step5, g27SevenStepped_step6,
    g27SevenStepped_step7, g27SevenStepped_step8, g27SevenStepped_step9,
    g27SevenStepped_step10, g27SevenStepped_step11, g27SevenStepped_step12,
    g27SevenStepped_step13, g27SevenStepped_step14, g27SevenStepped_step15]


end Erdos361.Certificates.LevBranches
