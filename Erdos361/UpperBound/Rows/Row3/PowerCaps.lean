module

public import Erdos361.Certificates.Row3Caps.Sound
public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.Row3Caps.Cover
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Rows.Row3.SixfoldLarge
import Erdos361.UpperBound.Rows.Row3.Supports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the physical power caps

The caps of range C: for actual steps of scale `Y ≥ 1/25` on multiples of `60060`, at scale
`a ≥ 1/25` with excess `P(67/220) > 3/55`, the window mass at any `t` with `h t ≤ 1 + Y` is at
most `β Y`, with `β = 1/6, 37/250, 13/100, 23/200` at `h = 6, 7, 8, 9`. A violation leaves a
support case or a sixfold order above `45` (`exists_supportIndex`); the support cases close by
the certificate (`support_case_false`) and by hand at `9-(8,1)` (`nine_eight_false`), and the
large sixfold orders by the chains of their classes (`sixfold_large_false`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared
open Certificates.Row3Caps (beta val_beta6 val_beta7 val_beta8 val_beta9)

/-- **The power caps**. At arity `6 ≤ h ≤ 9` the window mass at any
`t` with `h t ≤ 1 + Y` is at most `β Y`, `β` the density of `Certificates.Row3Caps.beta`. -/
theorem power_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} {h : ℕ} (hP : StandingProfile U S P a) (ha : 1 / 25 ≤ a)
    (hy : IsActualPeriod U S y Y) (hY : 1 / 25 ≤ Y) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    (hexcess : 3 / 55 < P (67 / 220)) (hh₀ : 6 ≤ h) (hh₁ : h ≤ 9) (hbudget : h * t ≤ 1 + Y) :
    windowMass P Y t ≤ (beta h).val * Y := by
  by_contra hviol
  push Not at hviol
  obtain ⟨e, T, b, w, B, he, -, hcase, hβ, hrank, hodd, heven, h0B, hwB, hbB, hgrow, hT, hz,
    hviol', hfix⟩ := exists_supportIndex hP ha hy hY h60060 hexcess hh₀ hh₁ hbudget hviol
  rcases hcase with hsupp | ⟨rfl, he45⟩
  · by_cases hne : (h, e, B.card) = (9, 8, 1)
    · simp only [Prod.mk.injEq] at hne
      obtain ⟨rfl, rfl, hcard⟩ := hne
      exact nine_eight_false hP ha hY h60060 hexcess hcard hβ h0B hwB hbB hT hz hy.tendsto
        hviol' hfix
    · exact support_case_false hP ha hY h60060 hexcess hh₀ hh₁ he hsupp hne hβ h0B hwB hbB hgrow
        hT hz hy.tendsto hviol' hfix
  · exact sixfold_large_false hP ha hY hexcess he45 hβ hrank hodd heven h0B hwB hgrow hT hz
      hy.tendsto hviol' hfix

/-- **The sixfold cap** `Z_Y(t) ≤ Y/6` at `6 t ≤ 1 + Y`. -/
theorem sixfold_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} (hP : StandingProfile U S P a) (ha : 1 / 25 ≤ a)
    (hy : IsActualPeriod U S y Y) (hY : 1 / 25 ≤ Y) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    (hexcess : 3 / 55 < P (67 / 220)) (hbudget : 6 * t ≤ 1 + Y) :
    windowMass P Y t ≤ 1 / 6 * Y := by
  have := power_cap (h := 6) hP ha hy hY h60060 hexcess le_rfl (by norm_num)
    (by push_cast; exact hbudget)
  rwa [val_beta6, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at this

/-- **The sevenfold cap** `Z_Y(t) ≤ 37 Y/250` at `7 t ≤ 1 + Y`. -/
theorem sevenfold_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} (hP : StandingProfile U S P a) (ha : 1 / 25 ≤ a)
    (hy : IsActualPeriod U S y Y) (hY : 1 / 25 ≤ Y) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    (hexcess : 3 / 55 < P (67 / 220)) (hbudget : 7 * t ≤ 1 + Y) :
    windowMass P Y t ≤ 37 / 250 * Y := by
  have := power_cap (h := 7) hP ha hy hY h60060 hexcess (by norm_num) (by norm_num)
    (by push_cast; exact hbudget)
  rwa [val_beta7, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at this

/-- **The eightfold cap** `Z_Y(t) ≤ 13 Y/100` at `8 t ≤ 1 + Y`. -/
theorem eightfold_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} (hP : StandingProfile U S P a) (ha : 1 / 25 ≤ a)
    (hy : IsActualPeriod U S y Y) (hY : 1 / 25 ≤ Y) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    (hexcess : 3 / 55 < P (67 / 220)) (hbudget : 8 * t ≤ 1 + Y) :
    windowMass P Y t ≤ 13 / 100 * Y := by
  have := power_cap (h := 8) hP ha hy hY h60060 hexcess (by norm_num) (by norm_num)
    (by push_cast; exact hbudget)
  rwa [val_beta8, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at this

/-- **The ninefold cap** `Z_Y(t) ≤ 23 Y/200` at `9 t ≤ 1 + Y`. -/
theorem ninefold_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} (hP : StandingProfile U S P a) (ha : 1 / 25 ≤ a)
    (hy : IsActualPeriod U S y Y) (hY : 1 / 25 ≤ Y) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    (hexcess : 3 / 55 < P (67 / 220)) (hbudget : 9 * t ≤ 1 + Y) :
    windowMass P Y t ≤ 23 / 200 * Y := by
  have := power_cap (h := 9) hP ha hy hY h60060 hexcess (by norm_num) le_rfl
    (by push_cast; exact hbudget)
  rwa [val_beta9, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at this

end Erdos361.Row3
