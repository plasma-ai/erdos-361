module

public import Erdos361.Certificates.Row3Caps.Sound
public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.UpperBound.Shared.Scaled
public import Erdos361.Exact.TenSideMidData
import Erdos361.Exact.TenSideMidPowerLarge
import Erdos361.Exact.TenSideMidPowerLayers
import Erdos361.Exact.TenSideMidPowerSupports
import Erdos361.Certificates.Row3Caps.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Power caps for actual periods at the order-ten switch -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared
open Certificates.Row3Caps (beta val_beta6 val_beta7 val_beta8 val_beta9)

/-- **The power caps**. At arity `6 ≤ h ≤ 9` the window mass at any
`t` with `h t ≤ 1 + Y` is at most `β Y`, `β` the density of `Certificates.Row3Caps.beta`. -/
theorem ten_side_mid_power {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} {h : ℕ} (D : TenSideMidSwitch U S P a)
    (hy : IsActualPeriod U S y Y) (hY : 1 / 25 ≤ Y) (hh₀ : 6 ≤ h) (hh₁ : h ≤ 9) (hbudget : h * t ≤ 1 + Y) :
    windowMass P Y t ≤ (beta h).val * Y := by
  have h60060 := D.hS.mono fun _ hn => hn.1
  by_contra hviol
  push Not at hviol
  obtain ⟨e, T, b, w, B, he, -, hcase, hβ, hrank, hodd, heven, h0B, hwB, hbB, hgrow, hT, hz,
    hviol', hfix⟩ := ten_mid_support_index D.hP D.ha hy hY h60060 D.hm hh₀ hh₁ hbudget hviol
  rcases hcase with hsupp | ⟨rfl, he45⟩
  · by_cases hne : (h, e, B.card) = (9, 8, 1)
    · simp only [Prod.mk.injEq] at hne
      obtain ⟨rfl, rfl, hcard⟩ := hne
      exact ten_mid_nine_eight_false D.hP D.ha.le hY h60060 D.hm hcard hβ h0B hwB hbB hT hz hy.tendsto
        hviol' hfix
    · exact ten_mid_support_false D.hP D.ha hY h60060 D.hm hh₀ hh₁ he hsupp hne hβ h0B hwB hbB hgrow
        hT hz hy.tendsto hviol' hfix
  · exact ten_mid_sixfold_large_false D.hP D.ha.le hY D.hm he45 hβ hrank hodd heven h0B hwB hgrow hT hz
      hy.tendsto hviol' hfix

/-- **The sixfold cap** `Z_Y(t) ≤ Y/6` at `6 t ≤ 1 + Y`. -/
theorem ten_side_mid_sixfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} (D : TenSideMidSwitch U S P a)
    (hy : IsActualPeriod U S y Y) (hY : 1 / 25 ≤ Y) (hbudget : 6 * t ≤ 1 + Y) :
    windowMass P Y t ≤ 1 / 6 * Y := by
  have := ten_side_mid_power (h := 6) D hy hY le_rfl (by norm_num)
    (by push_cast; exact hbudget)
  rwa [val_beta6, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at this

/-- **The sevenfold cap** `Z_Y(t) ≤ 37 Y/250` at `7 t ≤ 1 + Y`. -/
theorem ten_side_mid_sevenfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} (D : TenSideMidSwitch U S P a)
    (hy : IsActualPeriod U S y Y) (hY : 1 / 25 ≤ Y) (hbudget : 7 * t ≤ 1 + Y) :
    windowMass P Y t ≤ 37 / 250 * Y := by
  have := ten_side_mid_power (h := 7) D hy hY (by norm_num) (by norm_num)
    (by push_cast; exact hbudget)
  rwa [val_beta7, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at this

/-- **The eightfold cap** `Z_Y(t) ≤ 13 Y/100` at `8 t ≤ 1 + Y`. -/
theorem ten_side_mid_eightfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} (D : TenSideMidSwitch U S P a)
    (hy : IsActualPeriod U S y Y) (hY : 1 / 25 ≤ Y) (hbudget : 8 * t ≤ 1 + Y) :
    windowMass P Y t ≤ 13 / 100 * Y := by
  have := ten_side_mid_power (h := 8) D hy hY (by norm_num) (by norm_num)
    (by push_cast; exact hbudget)
  rwa [val_beta8, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at this

/-- **The ninefold cap** `Z_Y(t) ≤ 23 Y/200` at `9 t ≤ 1 + Y`. -/
theorem ten_side_mid_ninefold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} (D : TenSideMidSwitch U S P a)
    (hy : IsActualPeriod U S y Y) (hY : 1 / 25 ≤ Y) (hbudget : 9 * t ≤ 1 + Y) :
    windowMass P Y t ≤ 23 / 200 * Y := by
  have := ten_side_mid_power (h := 9) D hy hY (by norm_num) le_rfl
    (by push_cast; exact hbudget)
  rwa [val_beta9, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at this

end Erdos361.Reciprocal
