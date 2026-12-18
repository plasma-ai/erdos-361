module

public import Erdos361.UpperBound.Rows.Row1.PhaseIntegral
import Erdos361.UpperBound.Rows.Row1.EarlyProjection
import Erdos361.UpperBound.Rows.Row1.HalfPair
import Erdos361.UpperBound.Rows.Row1.TripleWidths
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two analytic short-scale intervals -/

@[expose] public section

open Filter Set

namespace Erdos361.Row1

open Shared

/-- The fourfold-pair projection estimate used by both integrals and the middle cells. -/
def QuarterPairPhaseCap : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y u v : ℝ} {y : ℕ → ℕ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 1 / 20 < P (79 / 280) →
    IsActualPeriod U S y Y → 0 ≤ u → u ≤ v → v ≤ 79 / 280 → 4 * (u + v) ≤ 1 + Y →
    windowMass P Y u + windowMass P Y v ≤ Y * (2 / 7)

/-- The refined full-slot projection estimate used by the second integral and middle cells. -/
def TopTriplePhaseCap : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ} {y : ℕ → ℕ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 1 / 20 < P (79 / 280) →
    IsActualPeriod U S y Y → earlyEnd ≤ a → a ≤ Y → windowMass P Y (79 / 280) ≤ (10 / 29) * Y

/-- The refined triple phase cap follows from the saturated orders and their profile widths. -/
theorem topTriplePhaseCap : TopTriplePhaseCap := by
  intro U S P a Y y hP h420 hex hy ha haY
  by_contra! h
  obtain ⟨e, b, B, horder, hdata, hb₀, hB, hrank, hfull, htail⟩ :=
    triple_excess_tails hP h420 hy ha haY h
  exact hex.not_ge (profile_le_of_triple_tails hP h420 ha horder
    (hdata.mono fun _ hn => hn.2.1) hb₀ hB hrank hfull htail)

/-- The first integral extends the vanishing range once the quarter-pair cap is supplied. -/
theorem scaled_early_of_quarter_cap (hcap : QuarterPairPhaseCap) :
    ScaledPrefixBound 420 (79 / 280) (1 / 20) (31 / 5040) earlyEnd := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ ha ha' hex => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have ha₀ : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha₀
  have htop := windowMass_top_le_threeEighths hP h420 hy
  apply hex.not_ge (profile_le_early_of_phase_caps hP ha₀ ha' ?_ ?_ ?_ htop)
  · intro t ht
    linarith [windowMass_le_oneSixteenth hP h420 ha hex (ha₀.le.trans ht.1) ht.2]
  · intro t ht
    obtain ⟨htLo, htHi⟩ := ht
    have haHi : a ≤ 65221 / 5150845 := ha'
    exact hcap (u := t) (v := (1 + a) / 4 - t) hP h420 hex hy
      (by linarith only [htLo, haHi]) (by linarith only [htHi])
      (by linarith only [htLo, haHi]) (by linarith)
  · intro t ht
    obtain ⟨htLo, htHi⟩ := ht
    have h := windowMass_pair_le_sixEleven (u := t) (v := (1 + a) / 2 - t) hP h420 hy
      (by linarith only [htLo, ha₀]) (by linarith only [htHi])
      (by linarith only [htLo]) (by linarith)
    linarith

/-- The second integral uses the one-sixteenth strip and the refined top and pair rates. -/
theorem scaled_short_of_phase_caps (hcap : QuarterPairPhaseCap) (hTriple : TopTriplePhaseCap) :
    ScaledPrefixBound 420 (79 / 280) (1 / 20) earlyEnd shortEnd := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ ha ha' hex => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have ha₀ : 0 < a := lt_of_lt_of_le (by norm_num [earlyEnd]) ha
  have hy := leastPositive_actualPeriod hP ha₀
  have htop := hTriple hP h420 hex hy ha le_rfl
  apply hex.not_ge (profile_le_short_of_phase_caps hP ha₀ ha' ?_ ?_ ?_ htop)
  · intro t ht
    have hLo : 31 / 5040 ≤ a := (by norm_num [earlyEnd] : (31 / 5040 : ℝ) ≤ earlyEnd).trans ha
    linarith [windowMass_le_oneSixteenth hP h420 hLo hex (ha₀.le.trans ht.1) ht.2]
  · intro t ht
    obtain ⟨htLo, htHi⟩ := ht
    have haHi : a ≤ 227911 / 10329634 := ha'
    exact hcap (u := t) (v := (1 + a) / 4 - t) hP h420 hex hy
      (by linarith only [htLo, haHi]) (by linarith only [htHi])
      (by linarith only [htLo, haHi]) (by linarith)
  · intro t ht
    obtain ⟨htLo, htHi⟩ := ht
    exact windowMass_pair_le_sixEleven (u := t) (v := (1 + a) / 2 - t) hP h420 hy
      (by linarith only [htLo, ha₀]) (by linarith only [htHi])
      (by linarith only [htLo]) (by linarith)

end Erdos361.Row1
