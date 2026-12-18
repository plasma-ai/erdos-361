module

public import Erdos361.Exact.FirstPlateauQuarterChecks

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

/-! # Quarter-pair checks for large orders -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row1.QuarterPairReplay.FirstPlateau

open Certificates (nat_lor)
open Certificates.Row0Missing13.CensusKernel
open Certificates.Row0FixedTop (rootSums rootSums_represents)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case23_1_checked : tailOK 23 1 (quarterPairRank 23 - 1) 23 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case24_12_checked : tailOK 24 12 (quarterPairRank 24 - 1) 24 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case27_3_checked : tailOK 27 3 (quarterPairRank 27 - 1) 27 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case27_9_checked : tailOK 27 9 (quarterPairRank 27 - 1) 27 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case31_1_checked : tailOK 31 1 (quarterPairRank 31 - 1) 31 rootSums 1 = true := by
  decide +kernel


end Erdos361.Row1.QuarterPairReplay.FirstPlateau
