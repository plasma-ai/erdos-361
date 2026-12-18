module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Tactic.IntervalCases

/-! # Translated Lev alternatives for the left growth donor -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left

open LevBranches

def leftGrowthBox : Box where
  s0 := NQ.ofFrac 133 440
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 91 1650
  a1 := NQ.ofFrac 623 10000
  clip := []
  rate := SQ.ofNQ (NQ.ofFrac 7 8)
  slope := SQ.ofNQ (NQ.ofFrac 4 13)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 26))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 4 1))
  divisor := 4620
  hmax := 18
  stepped := true
  dropEight := false

/-- Only the unit-step bracket between arities sixteen and seventeen is retained. -/
def leftGrowthSeam (d k h : ℕ) : Bool :=
  d == 1 && k == 1 && h == 16

def unitGrowthFamily (B : Box) (d k : ℕ) : Bool :=
  if B.divisor % d = 0 then
    infeasible ([levLower d k (B.first d k)] ++ B.packRows d k ++ B.base) &&
      (List.range' (B.first d k) (B.hmax + 1 - B.first d k)).all fun h =>
        leftGrowthSeam d k h || h % B.stride d != 0 ||
          infeasible ([levUpper d k h, levLower d k (h + B.stride d)] ++ B.packRows d k ++ B.base)
  else infeasible ([B.wideRow (k * d)] ++ B.base)

def leftGrowthStep (d : ℕ) : Bool :=
  (List.range' 1 (15 / d)).all (unitGrowthFamily leftGrowthBox d)

theorem leftGrowth_extra : leftGrowthBox.extraOK = true := by decide +kernel

theorem leftGrowth_steps : ∀ d ∈ List.range' 1 15, leftGrowthStep d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

end Erdos361.Certificates.Row26Left
