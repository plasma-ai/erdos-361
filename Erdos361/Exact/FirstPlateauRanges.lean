module

public import Erdos361.Exact.FirstPlateauCells
import Erdos361.Exact.FirstPlateauPair
import Erdos361.Exact.FirstPlateauPhase
import Erdos361.Exact.FirstPlateauVanishing
import Mathlib.Tactic.Linarith

/-! # The small minimum ranges at the first transition -/

@[expose] public section

open Filter

namespace Erdos361.Row1.FirstPlateau

/-- At the transition the density is exactly one twentieth. All
four comparisons exclude equality, including at their joins. -/
theorem ranges (hcap : QuarterCap) {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (hm : P (79 / 280) = 1 / 20) : 9 / 140 < a := by
  have h420 := hS.mono fun _ h => h.1
  by_contra! hu
  rcases le_or_gt a (1 / 280) with hv | hv
  · exact hm.ge.not_gt (vanishing hP hS ha hv)
  rcases lt_or_ge a shortEnd with hs | hs
  · exact phase hcap hP h420 hv.le hs hm.ge
  rcases le_or_gt a (59 / 1000) with he | he
  · exact middle hP h420 hs he hm.ge (selected_rows hcap)
  · exact four_windows hP hS he.le hu hm.ge

end Erdos361.Row1.FirstPlateau
