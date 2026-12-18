module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 24: the forbidden generator interval

On the ramp
`s ∈ [61/140, 4/9]` with target `B = (5s - 1)/11`, put `β = (24s - 7)/33 = (4s - 1 - 4B)/3`. If
the pair cap holds at a period of scale `Y ∈ [β, B]` for cutoffs up to `s`, the four reversed
windows of width `Y` below `τ = min(s, (1 + 7Y)/4)` cover the prefix through `τ`, since
`τ - 4Y ≤ (28 - 63s)/33 ≤ 1/60` lies below the least scale. So `P(τ) ≤ Y` and
`P(s) ≤ max(Y, s - 1/4 - 3Y/4) ≤ B`, which contradicts excess. -/

@[expose] public section

namespace Erdos361.Row24

open Shared

variable {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The forbidden generator interval.** Under excess at `s ∈ [61/140, 4/9]` and least scale
`a ≥ 1/60`, the pair cap up to `s` fails at every period scale
`Y ∈ [(24s - 7)/33, (5s - 1)/11]`. -/
theorem generator_excluded (hP : StandingProfile l S P a) {s Y : ℝ} (hs₀ : 61 / 140 ≤ s)
    (hs₁ : s ≤ 4 / 9) (ha : 1 / 60 ≤ a) (hcap : WindowPairCapUpTo P Y s)
    (hβ : (24 * s - 7) / 33 ≤ Y) (hYB : Y ≤ (5 * s - 1) / 11) (hB : (5 * s - 1) / 11 < P s) :
    False := by
  set τ := min s ((1 + 7 * Y) / 4) with hτ
  have hτs : τ ≤ s := min_le_left _ _
  have hτ₇ : 4 * τ ≤ 1 + 7 * Y := by linarith [min_le_right s ((1 + 7 * Y) / 4)]
  have hτ₃ : 3 * Y ≤ τ := le_min (by linarith) (by linarith)
  -- The four reversed windows cover the prefix through `τ`.
  have hsum := sum_windowMass_range P Y τ 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, zero_mul, one_mul, sub_zero, zero_add,
    profileZeroBelowScale l S P a hP.toIsProfile hP.scale (τ - 4 * Y) (by linarith)] at hsum
  have h₀₃ := hcap τ (τ - 3 * Y) (by linarith) hτs (by linarith) (by linarith) (by linarith)
  have h₁₂ := hcap (τ - Y) (τ - 2 * Y) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hsite := profile_sub_le hP.toIsProfile hτs
  rcases min_cases s ((1 + 7 * Y) / 4) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [hτ.trans h]

/-- **The hole.** Under excess at `s ∈ [61/140, 4/9]` and least scale `a ≥ 1/60`, if the pair
cap up to `s` holds at actual periods in `[β, B]`, then eventually along `U` no member of
`S n` lies in `[β n, B n]`, `β = (24s - 7)/33`, `B = (5s - 1)/11`: a sequence of such members
has a limiting scale in `[β, B]` by compactness. -/
theorem eventually_notMem_hole_of_interval {U : Ultrafilter ℕ} (hP : StandingProfile U S P a) {s : ℝ}
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha : 1 / 60 ≤ a) (hB : (5 * s - 1) / 11 < P s)
    (hperiod : ∀ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y →
      (24 * s - 7) / 33 ≤ Y → Y ≤ (5 * s - 1) / 11 → WindowPairCapUpTo P Y s) :
    ∀ᶠ n in U, ∀ z ∈ S n,
      ¬ ((24 * s - 7) / 33 * n ≤ z ∧ (z : ℝ) ≤ (5 * s - 1) / 11 * n) := by
  classical
  by_contra hfreq
  have hex : ∀ᶠ n in U, ∃ z ∈ S n,
      (24 * s - 7) / 33 * n ≤ z ∧ (z : ℝ) ≤ (5 * s - 1) / 11 * n := by
    refine (Ultrafilter.eventually_not.mpr hfreq).mono fun n hn => ?_
    push Not at hn
    exact hn
  -- A member sequence in the hole.
  set y : ℕ → ℕ := fun n => if h : ∃ z ∈ S n,
    (24 * s - 7) / 33 * n ≤ z ∧ (z : ℝ) ≤ (5 * s - 1) / 11 * n then h.choose else 0 with hydef
  have hy : ∀ᶠ n in U, y n ∈ S n ∧
      (24 * s - 7) / 33 * n ≤ y n ∧ (y n : ℝ) ≤ (5 * s - 1) / 11 * n :=
    hex.mono fun n hn => by
      simp only [hydef, dite_eq_left hn]
      exact hn.choose_spec
  -- Its limiting scale lies in `[β, B]`.
  have hIcc : ∀ᶠ n in U, (y n : ℝ) / n ∈ Set.Icc ((24 * s - 7) / 33) ((5 * s - 1) / 11) := by
    filter_upwards [hy, hP.le_atTop (Filter.eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    exact ⟨(le_div_iff₀ hn').mpr hn.2.1, (div_le_iff₀ hn').mpr hn.2.2⟩
  obtain ⟨Y, hY, hYlim⟩ := isCompact_Icc.ultrafilter_le_nhds
    (U.map fun n => (y n : ℝ) / n) (Filter.le_principal_iff.mpr (Ultrafilter.mem_map.mpr hIcc))
  have hper : IsActualPeriod U S y Y :=
    ⟨hy.mono fun _ hn => hn.1, hYlim, by linarith [hY.1]⟩
  exact generator_excluded hP hs₀ hs₁ ha (hperiod y Y hper hY.1 hY.2) hY.1 hY.2 hB

/-- A cap at every actual period gives the generator hole. -/
theorem eventually_notMem_hole {U : Ultrafilter ℕ} (hP : StandingProfile U S P a) {s : ℝ}
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha : 1 / 60 ≤ a) (hB : (5 * s - 1) / 11 < P s)
    (hperiod : ∀ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y → WindowPairCapUpTo P Y s) :
    ∀ᶠ n in U, ∀ z ∈ S n,
      ¬ ((24 * s - 7) / 33 * n ≤ z ∧ (z : ℝ) ≤ (5 * s - 1) / 11 * n) :=
  eventually_notMem_hole_of_interval hP hs₀ hs₁ ha hB fun y Y hy _ _ => hperiod y Y hy

end Erdos361.Row24
