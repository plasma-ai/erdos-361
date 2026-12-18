module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives: Transition (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- The sixfold side of the upper transition. -/
def transition : Box where
  s0 := NQ.ofFrac 133 440
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 623 10000
  a1 := NQ.ofFrac 8 125
  clip := [row (SQ.ofNQ (NQ.ofFrac 6 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 13 1))) (nat 0) (SQ.ofNQ (NQ.ofFrac 1 1))]
  rate := SQ.negate (SQ.ofNQ (NQ.ofFrac 83 1000))
  slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 9 13))
  intercept := SQ.ofNQ (NQ.ofFrac 11 52)
  top0 := SQ.ofNQ (NQ.ofFrac 1 2)
  topS := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 2))
  divisor := 4620
  hmax := 16
  stepped := true
  dropEight := false

theorem transition_extra : transition.extraOK = true := by decide +kernel

theorem transition_step1 : transition.stepOK 1 = true := by decide +kernel

theorem transition_step2 : transition.stepOK 2 = true := by decide +kernel

theorem transition_step3 : transition.stepOK 3 = true := by decide +kernel

theorem transition_step4 : transition.stepOK 4 = true := by decide +kernel

theorem transition_step5 : transition.stepOK 5 = true := by decide +kernel

theorem transition_step6 : transition.stepOK 6 = true := by decide +kernel

theorem transition_step7 : transition.stepOK 7 = true := by decide +kernel

theorem transition_step8 : transition.stepOK 8 = true := by decide +kernel

theorem transition_step9 : transition.stepOK 9 = true := by decide +kernel

theorem transition_step10 : transition.stepOK 10 = true := by decide +kernel

theorem transition_step11 : transition.stepOK 11 = true := by decide +kernel

theorem transition_step12 : transition.stepOK 12 = true := by decide +kernel

theorem transition_step13 : transition.stepOK 13 = true := by decide +kernel

theorem transition_step14 : transition.stepOK 14 = true := by decide +kernel

theorem transition_step15 : transition.stepOK 15 = true := by decide +kernel

theorem transition_steps : ∀ d ∈ List.range' 1 15, transition.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d
  exacts [transition_step1, transition_step2, transition_step3, transition_step4, transition_step5, transition_step6, transition_step7, transition_step8, transition_step9, transition_step10, transition_step11, transition_step12, transition_step13, transition_step14, transition_step15]

end Erdos361.Certificates.LevBranches
