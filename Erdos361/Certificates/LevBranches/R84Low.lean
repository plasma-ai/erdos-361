module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives for the lower interval of row 21 -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- Row 21: `[3/10, 7/23] × [39/1000, 1/25]`
with score coefficient `1 + 4/25` against `(4s - 3/5)/11` on multiples of 420. -/
def r84Low : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 39 1000
  a1 := NQ.ofFrac 1 25
  clip := []
  rate := SQ.ofNQ (NQ.ofFrac 29 25)
  slope := SQ.ofNQ (NQ.ofFrac 4 11)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 55))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 5 1))
  divisor := 420
  hmax := 25
  stepped := false
  dropEight := false

theorem r84Low_extra : r84Low.extraOK = true := by decide +kernel

theorem r84Low_step1 : r84Low.stepOK 1 = true := by decide +kernel

theorem r84Low_step2 : r84Low.stepOK 2 = true := by decide +kernel

theorem r84Low_step3 : r84Low.stepOK 3 = true := by decide +kernel

theorem r84Low_step4 : r84Low.stepOK 4 = true := by decide +kernel

theorem r84Low_step5 : r84Low.stepOK 5 = true := by decide +kernel

theorem r84Low_step6 : r84Low.stepOK 6 = true := by decide +kernel

theorem r84Low_step7 : r84Low.stepOK 7 = true := by decide +kernel

theorem r84Low_step8 : r84Low.stepOK 8 = true := by decide +kernel

theorem r84Low_step9 : r84Low.stepOK 9 = true := by decide +kernel

theorem r84Low_step10 : r84Low.stepOK 10 = true := by decide +kernel

theorem r84Low_step11 : r84Low.stepOK 11 = true := by decide +kernel

theorem r84Low_step12 : r84Low.stepOK 12 = true := by decide +kernel

theorem r84Low_step13 : r84Low.stepOK 13 = true := by decide +kernel

theorem r84Low_step14 : r84Low.stepOK 14 = true := by decide +kernel

theorem r84Low_step15 : r84Low.stepOK 15 = true := by decide +kernel

theorem r84Low_steps : ∀ d ∈ List.range' 1 15, r84Low.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [r84Low_step1, r84Low_step2, r84Low_step3, r84Low_step4, r84Low_step5, r84Low_step6, r84Low_step7, r84Low_step8, r84Low_step9, r84Low_step10, r84Low_step11, r84Low_step12, r84Low_step13, r84Low_step14, r84Low_step15]

end Erdos361.Certificates.LevBranches
