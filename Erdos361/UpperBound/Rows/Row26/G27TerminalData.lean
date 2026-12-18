module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev branches for the G27 terminal strips

The strict excess row is checked by exact elimination on every translated Lev branch. The
checker derives the branch rows from the boxes. -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- The terminal strip on multiples of 420, clipped by the sixfold budget. -/
def g27Terminal420 : Box where
  s0 := NQ.ofFrac 7 23
  s1 := NQ.ofFrac 43 140
  a0 := NQ.ofFrac 63 1000
  a1 := NQ.ofFrac 327 5000
  clip := [row (SQ.ofNQ (NQ.ofFrac 6 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 13 1))) (nat 0)
    (SQ.ofNQ (NQ.ofFrac 1 1))]
  rate := SQ.negate (SQ.ofNQ (NQ.ofFrac 83 1000))
  slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 7 11))
  intercept := SQ.ofNQ (NQ.ofFrac 43 220)
  top0 := SQ.ofNQ (NQ.ofFrac 1 2)
  topS := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 2))
  divisor := 420
  hmax := 16
  stepped := true
  dropEight := false

theorem g27Terminal420_extra : g27Terminal420.extraOK = true := by decide +kernel

theorem g27Terminal420_step1 : g27Terminal420.stepOK 1 = true := by decide +kernel

theorem g27Terminal420_step2 : g27Terminal420.stepOK 2 = true := by decide +kernel

theorem g27Terminal420_step3 : g27Terminal420.stepOK 3 = true := by decide +kernel

theorem g27Terminal420_step4 : g27Terminal420.stepOK 4 = true := by decide +kernel

theorem g27Terminal420_step5 : g27Terminal420.stepOK 5 = true := by decide +kernel

theorem g27Terminal420_step6 : g27Terminal420.stepOK 6 = true := by decide +kernel

theorem g27Terminal420_step7 : g27Terminal420.stepOK 7 = true := by decide +kernel

theorem g27Terminal420_step8 : g27Terminal420.stepOK 8 = true := by decide +kernel

theorem g27Terminal420_step9 : g27Terminal420.stepOK 9 = true := by decide +kernel

theorem g27Terminal420_step10 : g27Terminal420.stepOK 10 = true := by decide +kernel

theorem g27Terminal420_step11 : g27Terminal420.stepOK 11 = true := by decide +kernel

theorem g27Terminal420_step12 : g27Terminal420.stepOK 12 = true := by decide +kernel

theorem g27Terminal420_step13 : g27Terminal420.stepOK 13 = true := by decide +kernel

theorem g27Terminal420_step14 : g27Terminal420.stepOK 14 = true := by decide +kernel

theorem g27Terminal420_step15 : g27Terminal420.stepOK 15 = true := by decide +kernel

theorem g27Terminal420_steps : ∀ d ∈ List.range' 1 15, g27Terminal420.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [g27Terminal420_step1, g27Terminal420_step2, g27Terminal420_step3,
    g27Terminal420_step4, g27Terminal420_step5, g27Terminal420_step6,
    g27Terminal420_step7, g27Terminal420_step8, g27Terminal420_step9,
    g27Terminal420_step10, g27Terminal420_step11, g27Terminal420_step12,
    g27Terminal420_step13, g27Terminal420_step14, g27Terminal420_step15]


/-- The terminal strip on multiples of 4620, including the equality at the cutoff 11/36. -/
def g27Terminal4620 : Box where
  s0 := NQ.ofFrac 7 23
  s1 := NQ.ofFrac 11 36
  a0 := NQ.ofFrac 623 10000
  a1 := NQ.ofFrac 327 5000
  clip := [row (SQ.ofNQ (NQ.ofFrac 144 13)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 31 1))) (nat 0)
    (SQ.ofNQ (NQ.ofFrac 18 13))]
  rate := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 12))
  slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 9 13))
  intercept := SQ.ofNQ (NQ.ofFrac 11 52)
  top0 := SQ.ofNQ (NQ.ofFrac 1 2)
  topS := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 2))
  divisor := 4620
  hmax := 16
  stepped := true
  dropEight := false

theorem g27Terminal4620_extra : g27Terminal4620.extraOK = true := by decide +kernel

theorem g27Terminal4620_step1 : g27Terminal4620.stepOK 1 = true := by decide +kernel

theorem g27Terminal4620_step2 : g27Terminal4620.stepOK 2 = true := by decide +kernel

theorem g27Terminal4620_step3 : g27Terminal4620.stepOK 3 = true := by decide +kernel

theorem g27Terminal4620_step4 : g27Terminal4620.stepOK 4 = true := by decide +kernel

theorem g27Terminal4620_step5 : g27Terminal4620.stepOK 5 = true := by decide +kernel

theorem g27Terminal4620_step6 : g27Terminal4620.stepOK 6 = true := by decide +kernel

theorem g27Terminal4620_step7 : g27Terminal4620.stepOK 7 = true := by decide +kernel

theorem g27Terminal4620_step8 : g27Terminal4620.stepOK 8 = true := by decide +kernel

theorem g27Terminal4620_step9 : g27Terminal4620.stepOK 9 = true := by decide +kernel

theorem g27Terminal4620_step10 : g27Terminal4620.stepOK 10 = true := by decide +kernel

theorem g27Terminal4620_step11 : g27Terminal4620.stepOK 11 = true := by decide +kernel

theorem g27Terminal4620_step12 : g27Terminal4620.stepOK 12 = true := by decide +kernel

theorem g27Terminal4620_step13 : g27Terminal4620.stepOK 13 = true := by decide +kernel

theorem g27Terminal4620_step14 : g27Terminal4620.stepOK 14 = true := by decide +kernel

theorem g27Terminal4620_step15 : g27Terminal4620.stepOK 15 = true := by decide +kernel

theorem g27Terminal4620_steps : ∀ d ∈ List.range' 1 15, g27Terminal4620.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [g27Terminal4620_step1, g27Terminal4620_step2, g27Terminal4620_step3,
    g27Terminal4620_step4, g27Terminal4620_step5, g27Terminal4620_step6,
    g27Terminal4620_step7, g27Terminal4620_step8, g27Terminal4620_step9,
    g27Terminal4620_step10, g27Terminal4620_step11, g27Terminal4620_step12,
    g27Terminal4620_step13, g27Terminal4620_step14, g27Terminal4620_step15]


end Erdos361.Certificates.LevBranches
