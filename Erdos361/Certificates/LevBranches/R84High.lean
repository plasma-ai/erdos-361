module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives for the upper interval of row 21 -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- Row 21: `[3/10, 7/23] × [1/25, 33/800]`
with score coefficient `1 + 37/250` against `(4s - 3/5)/11` on multiples of 420. -/
def r84High : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 1 25
  a1 := NQ.ofFrac 33 800
  clip := []
  rate := SQ.ofNQ (NQ.ofFrac 287 250)
  slope := SQ.ofNQ (NQ.ofFrac 4 11)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 55))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 5 1))
  divisor := 420
  hmax := 25
  stepped := false
  dropEight := false

theorem r84High_extra : r84High.extraOK = true := by decide +kernel

theorem r84High_step1 : r84High.stepOK 1 = true := by decide +kernel

theorem r84High_step2 : r84High.stepOK 2 = true := by decide +kernel

theorem r84High_step3 : r84High.stepOK 3 = true := by decide +kernel

theorem r84High_step4 : r84High.stepOK 4 = true := by decide +kernel

theorem r84High_step5 : r84High.stepOK 5 = true := by decide +kernel

theorem r84High_step6 : r84High.stepOK 6 = true := by decide +kernel

theorem r84High_step7 : r84High.stepOK 7 = true := by decide +kernel

theorem r84High_step8 : r84High.stepOK 8 = true := by decide +kernel

theorem r84High_step9 : r84High.stepOK 9 = true := by decide +kernel

theorem r84High_step10 : r84High.stepOK 10 = true := by decide +kernel

theorem r84High_step11 : r84High.stepOK 11 = true := by decide +kernel

theorem r84High_step12 : r84High.stepOK 12 = true := by decide +kernel

theorem r84High_step13 : r84High.stepOK 13 = true := by decide +kernel

theorem r84High_step14 : r84High.stepOK 14 = true := by decide +kernel

theorem r84High_step15 : r84High.stepOK 15 = true := by decide +kernel

theorem r84High_steps : ∀ d ∈ List.range' 1 15, r84High.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [r84High_step1, r84High_step2, r84High_step3, r84High_step4, r84High_step5, r84High_step6, r84High_step7, r84High_step8, r84High_step9, r84High_step10, r84High_step11, r84High_step12, r84High_step13, r84High_step14, r84High_step15]

end Erdos361.Certificates.LevBranches
