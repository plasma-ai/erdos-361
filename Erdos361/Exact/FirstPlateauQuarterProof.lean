module

public import Erdos361.Exact.FirstPlateauQuarter
public import Erdos361.Exact.FirstPlateauQuarterChecks
import Erdos361.Exact.FirstPlateauQuarterSound
import Erdos361.Exact.FirstPlateauQuarterLow
import Erdos361.Exact.FirstPlateauQuarterHigh
import all Erdos361.UpperBound.Rows.Row1.QuarterPairReplay
import Erdos361.Certificates.Row0FixedTop.Sound
import Erdos361.Certificates.Row0Missing13.CensusBounds

/-! # The strict comparison for all quarter-pair supports -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row1.QuarterPairReplay.FirstPlateau

open Certificates.Row0Missing13.CensusKernel
open Certificates.Row0FixedTop (rootSums rootSums_represents)

/-- Replay the exceptional support and width comparisons using exact rational arithmetic. -/
theorem cases_checked : comparisonCases.all (fun (e, b) =>
    tailOK e b (quarterPairRank e - 1) e rootSums 1) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [comparisonCases, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case8_4_checked
  · exact case9_3_checked
  · exact case11_1_checked
  · exact case13_1_checked
  · exact case16_4_checked
  · exact case16_8_checked
  · exact case17_1_checked
  · exact case19_1_checked
  · exact case23_1_checked
  · exact case24_12_checked
  · exact case27_3_checked
  · exact case27_9_checked
  · exact case31_1_checked

/-- The finite comparison of every normalized tail and prefix support. -/
theorem comparison : Row1.FirstPlateau.QuarterComparison := by
  intro e b _ he hb hbe hbd hg D T hD hcard hmiss hT hmissT z μ hw
  have hok := List.all_eq_true.mp cases_checked (e, b) (mem_cases he hb hbe hbd hg)
  have hmiss' : (b : ZMod e) ∉ power 4 D := by rwa [power_four]
  refine tailOK_sound hbe hcard hmiss' hT hmissT hw e rootSums 1 {0}
    hok rootSums_represents (by simp) (Finset.singleton_subset_iff.mpr hD) ?_
  intro r _ hr
  rw [Finset.mem_singleton] at hr
  exact Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero r).mpr hr)

end Erdos361.Row1.QuarterPairReplay.FirstPlateau
