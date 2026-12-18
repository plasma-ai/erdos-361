module

import all Erdos361.UpperBound.Rows.Row1.Short
public import Erdos361.Exact.FirstPlateauQuarter
import Erdos361.Exact.FirstPlateauTriple
import Erdos361.Exact.FirstPlateauStrip

public import Erdos361.UpperBound.Rows.Row1.PhaseIntegral
import Erdos361.UpperBound.Rows.Row1.EarlyProjection
import Erdos361.UpperBound.Rows.Row1.HalfPair
import Erdos361.UpperBound.Rows.Row1.TripleWidths
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two integral ranges below the checked cells -/

@[expose] public section

open Filter Set

namespace Erdos361.Row1.FirstPlateau

open Shared

/-- The improved first strip gives room at the first transition.
The finite cells take over at the second transition. -/
theorem phase {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hcap : QuarterCap) (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 1 / 280 ≤ a) (ha' : a < shortEnd) (hex : 1 / 20 ≤ P (79 / 280)) : False := by
  have ha₀ : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha₀
  have hI := short_phase_integral (r := 1 / 16) (q := 2 / 7) (c := 6 / 11) hP ha₀ ha'.le
    (fun t ht => by linarith [strip_bound hP h420 ha hex (ha₀.le.trans ht.1) ht.2])
    (fun t ht => by
      obtain ⟨htLo, htHi⟩ := ht
      have haHi : a < 227911 / 10329634 := ha'
      exact hcap (u := t) (v := (1 + a) / 4 - t) hP h420 hex hy
        (by linarith only [htLo, haHi]) (by linarith only [htHi])
        (by linarith only [htLo, haHi]) (by linarith))
    (fun t ht => by
      obtain ⟨htLo, htHi⟩ := ht
      exact windowMass_pair_le_sixEleven (u := t) (v := (1 + a) / 2 - t) hP h420 hy
        (by linarith only [htLo, ha₀]) (by linarith only [htHi])
        (by linarith only [htLo]) (by linarith))
  rcases le_or_gt a earlyEnd with he | he
  · have ht := windowMass_top_le_threeEighths hP h420 hy
    have hf := prefix_le_phase_integral_add_fee hP ha₀ ht (by norm_num)
    unfold earlyEnd at he
    norm_num at hf hI
    linarith only [hf, hI, he, ha₀, hex]
  · have ht := triple_cap hP h420 hex hy he.le le_rfl
    have hf := prefix_le_phase_integral_add_fee hP ha₀ ht (by norm_num)
    unfold shortEnd at ha'
    norm_num at hf hI
    linarith only [hf, hI, ha', hex]

end Erdos361.Row1.FirstPlateau
