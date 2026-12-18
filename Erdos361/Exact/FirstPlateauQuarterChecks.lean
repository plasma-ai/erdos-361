module

public import Erdos361.UpperBound.Rows.Row1.QuarterPairReplay
import all Erdos361.UpperBound.Rows.Row1.QuarterPairReplay
import Erdos361.Certificates.Dense.Sound
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
public import Erdos361.Certificates.Row0FixedTop.Sound
import Erdos361.Certificates.Row0Missing13.CensusBounds
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict width comparisons for quarter pairs -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row1.QuarterPairReplay.FirstPlateau

open Certificates (nat_lor)
open Certificates.Row0Missing13.CensusKernel
open Certificates.Row0FixedTop (rootSums rootSums_represents)

/-- The affine bound for a dual is largest at zero when its combined slope is nonpositive. -/
def dualOK (e b : ℕ) (sums : Sums) (active : ℕ) (dual : Dual) : Bool :=
  dual.all (fun p => decide (0 ≤ p.2) && p.1.valid e b sums active) &&
    (0 :: labels e active).all (fun r => decide (1 ≤
      (dual.map fun p => p.2 * (p.1.labels.count r : ℚ)).sum)) &&
    decide ((dual.map fun p => p.2 * p.1.slope).sum ≤ 0) &&
    decide ((dual.map fun p => p.2 * p.1.intercept).sum < (e : ℚ) / 20)

/-- The five upper bounds on a given pool of possible prefix labels. -/
def widthOK (e b : ℕ) (sums : Sums) (pool : ℕ) : Bool :=
  (List.range 5).all fun i => decide
    (cutoff - (i : ℚ) / 40 + ((labels e pool).map (oneLabelWidth e b sums i)).sum < (e : ℚ) / 20)

/-- Check all compatible continuations, stopping when the optimistic pool already fits. -/
def prefixOK (e b : ℕ) (sums : Sums) (small : ℕ → Bool) (chosen : ℕ) : List ℕ → Bool
  | [] => small chosen || dualOK e b sums chosen (hardDual e b sums.one chosen)
  | r :: rs =>
    small (Nat.lor chosen (maskOf (r :: rs))) ||
      (prefixOK e b sums small chosen rs &&
        (!compatible e b sums chosen r ||
          prefixOK e b sums small (Nat.lor chosen (bit r)) rs))

/-- The complete prefix check for a fixed saturated tail. -/
def checkPrefixes (e b : ℕ) (sums : Sums) : Bool :=
  prefixOK e b sums (widthOK e b sums) 0 ((List.range' 1 (e - 1)).filter (compatible e b sums 0))

/-- Search only increasing supports whose fourfold sumset still omits the target. -/
def tailOK (e b size : ℕ) : ℕ → Sums → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, sums, start =>
    if rank e sums.one = size then checkPrefixes e b sums else
      (List.range' start (e - start)).all fun x =>
        (extend e sums x).four.testBit b || tailOK e b size fuel (extend e sums x) (x + 1)

end Erdos361.Row1.QuarterPairReplay.FirstPlateau
