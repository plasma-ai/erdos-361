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

/-! # Quarter-pair checks for small orders -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row1.QuarterPairReplay.FirstPlateau

open Certificates (nat_lor)
open Certificates.Row0Missing13.CensusKernel
open Certificates.Row0FixedTop (rootSums rootSums_represents)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case8_4_checked : tailOK 8 4 (quarterPairRank 8 - 1) 8 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case9_3_checked : tailOK 9 3 (quarterPairRank 9 - 1) 9 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case11_1_checked : tailOK 11 1 (quarterPairRank 11 - 1) 11 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case13_1_checked : tailOK 13 1 (quarterPairRank 13 - 1) 13 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case16_4_checked : tailOK 16 4 (quarterPairRank 16 - 1) 16 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case16_8_checked : tailOK 16 8 (quarterPairRank 16 - 1) 16 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case17_1_checked : tailOK 17 1 (quarterPairRank 17 - 1) 17 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem case19_1_checked : tailOK 19 1 (quarterPairRank 19 - 1) 19 rootSums 1 = true := by
  decide +kernel


end Erdos361.Row1.QuarterPairReplay.FirstPlateau
