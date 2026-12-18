module

public import Erdos361.UpperBound.Rows.Row20.ShortFixed
import Erdos361.UpperBound.Rows.T6.ShiftedStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The analytic short-minimum cover for the order-eleven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Row20

open Shared

/-- The stronger sixfold charge used at the center of eleven windows near the
top of the short-minimum range. -/
def ShortStrongSixfold : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    267 / 10000 ≤ a → a ≤ middleStart → benchmark < P anchor →
    ∀ t : ℝ, 0 ≤ t → t ≤ right - 5 * (267 / 10000) → 6 * t ≤ 1 + a →
      windowMass P a t ≤ 7 * a / 40

private theorem ordinaryShort {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ}
    (hP : StandingProfile U S P a) (hs₀ : left ≤ s) (hs₁ : s ≤ right) (ha₀ : shortStart ≤ a)
    (ha₁ : a ≤ 3 / 112)
    (htripled : ∀ u v : ℝ, 0 ≤ u → u ≤ right → 0 ≤ v → v ≤ right → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 4 * a / 11) : P s ≤ ramp s := by
  have ha : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le ha₀
  let c := (3 * s - 3 / 10) / 2
  let k := ⌊c / a⌋₊
  have hc₀ : 0 ≤ c := by dsimp [c]; norm_num [left] at hs₀; linarith
  have hk₀ : 11 ≤ k := by
    apply Nat.le_floor
    apply (le_div_iff₀ ha).mpr
    change (11 : ℝ) * a ≤ c
    dsimp [c]
    norm_num [left] at hs₀
    linarith
  have hka : (k : ℝ) * a ≤ c := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hc₀ ha.le))
  have hnext : c < ((k : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (c / a))
  have hk₁ : (k : ℝ) ≤ 23 := by
    have hlt : c / a < 24 := (div_lt_iff₀ ha).mpr (by
      dsimp [c]
      norm_num [shortStart, right] at ha₀ hs₁
      linarith)
    have h₀ := (Nat.floor_le (div_nonneg hc₀ ha.le)).trans_lt hlt
    have h₁ : k < 24 := by exact_mod_cast h₀
    exact_mod_cast (show k ≤ 23 by omega)
  have hk₀' : (11 : ℝ) ≤ k := by exact_mod_cast hk₀
  have hkadd : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hbudget : 66 * (s - 1 / 6 - ramp s) ≤ (21 * (k : ℝ) - 22) * a := by
    have h₀ := mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ (33 / 2 : ℝ) * k + 81 by positivity)
    norm_num [right] at h₀
    have h₁ : (33 / 2 * (k : ℝ) + 81) * s ≤ 121 / 20 * (k : ℝ) + 25 / 2 := by
      nlinarith only [h₀, hk₀']
    have h₂ : (48 * s - 46 / 5) * ((k : ℝ) + 1) ≤ (21 * (k : ℝ) - 22) * c := by
      dsimp [c]
      nlinarith only [h₁]
    have h₃ := mul_le_mul_of_nonneg_left hnext.le (show 0 ≤ 21 * (k : ℝ) - 22 by linarith)
    apply le_of_mul_le_mul_right _ hkadd
    unfold ramp
    nlinarith only [h₂, h₃]
  have hpacking : 11 * (s - ramp s) ≤ (9 * (k : ℝ) + 11) * a := by
    have h₀ := mul_le_mul_of_nonneg_left hs₀ (show 0 ≤ (11 / 2 : ℝ) * k + 17 / 2 by positivity)
    norm_num [left] at h₀
    have h₁ : 33 / 20 * (k : ℝ) + 39 / 20 ≤ (11 / 2 * (k : ℝ) + 17 / 2) * s := by
      nlinarith only [h₀, hk₁]
    have h₂ : (8 * s + 3 / 10) * ((k : ℝ) + 1) ≤ (9 * (k : ℝ) + 11) * c := by
      dsimp [c]
      nlinarith only [h₁]
    have h₃ := mul_le_mul_of_nonneg_left hnext.le (show 0 ≤ 9 * (k : ℝ) + 11 by positivity)
    apply le_of_mul_le_mul_right _ hkadd
    unfold ramp
    nlinarith only [h₂, h₃]
  have hgoal : (2 * (k : ℝ) / 11) * a ≤ ramp s := by
    unfold ramp
    dsimp [c] at hka
    linarith
  exact shortSiteRule hP ha ((by norm_num [left] : 0 ≤ left).trans hs₀) hs₁
    (by omega : 0 < k) hbudget hpacking hgoal htripled

private theorem boostedEleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ}
    (hP : StandingProfile U S P a) (hs₀ : left ≤ s) (hs₁ : s ≤ right) (ha₀ : 3 / 112 ≤ a)
    (ha₁ : a ≤ middleStart)
    (htripled : ∀ u v : ℝ, 0 ≤ u → u ≤ right → 0 ≤ v → v ≤ right → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 4 * a / 11)
    (hsixfold : ∀ t : ℝ, 0 ≤ t → t ≤ right - 5 * (267 / 10000) → 6 * t ≤ 1 + a →
      windowMass P a t ≤ 7 * a / 40) : P s ≤ 877 * a / 440 := by
  have ha : 0 < a := by linarith
  have hs : 0 ≤ s := (by norm_num [left] : 0 ≤ left).trans hs₀
  have hs3 : (3 : ℝ) * s ≤ 1 := by norm_num [right] at hs₁; linarith
  have hbudget : 6 * s - 30 * a ≤ 1 + a := by norm_num [right] at hs₁; linarith
  let f (i : ℕ) := windowMass P a (s - (i : ℝ) * a)
  have gate (u v : ℝ) (hu : 0 ≤ u) (hus : u ≤ s) (hv : 0 ≤ v) (hvs : v ≤ s)
      (hb : (3 : ℝ) * (u + v) ≤ 1 + a) :
      windowMass P a u + windowMass P a v ≤ (4 / 11) * a := by
    have h := htripled u v hu (hus.trans hs₁) hv (hvs.trans hs₁) hb
    linarith
  have hpairs (i : ℕ) (hi : i ∈ Finset.range 5) : f i + f (10 - i) ≤ (4 / 11) * a := by
    have hlt := Finset.mem_range.mp hi
    have horder : i ≤ 10 - i := by omega
    have hcast : (i : ℝ) + ((10 - i : ℕ) : ℝ) = 10 := by exact_mod_cast (show i + (10 - i) = 10 by omega)
    have hz : (s - (i : ℝ) * a) + (s - ((10 - i : ℕ) : ℝ) * a) - (1 + a) / ((3 : ℕ) : ℝ) ≤ 0 := by
      nlinarith only [hbudget, congrArg (fun x : ℝ => x * a) hcast]
    have hh := T6.shiftedPairGap hP ha (h := 3) (by decide) horder hs hs3 gate
    rw [max_eq_left hz, zero_div, add_zero] at hh
    exact hh
  have hsum := Finset.sum_le_sum hpairs
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hc₀ : 0 ≤ s - 5 * a := by norm_num [left, middleStart] at hs₀ ha₁; linarith
  have hc₁ : s - 5 * a ≤ right - 5 * (267 / 10000) := by linarith
  have hcenter := hsixfold (s - 5 * a) hc₀ hc₁ (by linarith)
  have hres : s - (11 : ℝ) * a ≤ a := by norm_num [right] at hs₁; linarith
  have hcount : P s = ∑ i ∈ Finset.range 11, f i := windowTelescoping hP s 11 hres
  have hdecomp : (∑ i ∈ Finset.range 5, (f i + f (10 - i))) + f 5 = ∑ i ∈ Finset.range 11, f i := by
    norm_num [Finset.sum_range_succ]
    ring
  have hmid : f 5 ≤ 7 * a / 40 := by simpa [f] using hcenter
  linarith

/-- The short-minimum range over the full ramp follows from the ordinary tripled gate
and the stronger sixfold cap on the last scale interval. -/
theorem shortUniform_of_gates (htripled : ShortTripledGate) (hsixfold : ShortStrongSixfold)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : shortStart ≤ a) (ha₁ : a ≤ middleStart) (hs₀ : left ≤ s) (hs₁ : s ≤ right)
    (hex : benchmark < P anchor) : P s ≤ ramp s := by
  have htrip := htripled U S P a hP hS ha₀ ha₁ hex
  by_cases ha : a ≤ 3 / 112
  · exact ordinaryShort hP hs₀ hs₁ ha₀ ha htrip
  · have ha' : 3 / 112 ≤ a := le_of_not_ge ha
    let switch : ℝ := 1 / 10 + (877 / 120) * a
    by_cases hs : s ≤ switch
    · have hpos : 0 < a := by linarith
      have hnonneg : 0 ≤ s := (by norm_num [left] : 0 ≤ left).trans hs₀
      refine shortSiteRule hP hpos hnonneg hs₁ (k := 10) (by decide) ?_ ?_ ?_ htrip
      · dsimp [switch] at hs
        norm_num [ramp, middleStart] at ha₁ ⊢
        linarith
      · dsimp [switch] at hs
        norm_num [ramp]
        linarith
      · norm_num [ramp, left, middleStart] at hs₀ ha₁ ⊢
        linarith
    · have hbound := boostedEleven hP hs₀ hs₁ ha' ha₁ htrip
        (hsixfold U S P a hP hS (by linarith) ha₁ hex)
      have hgoal : 877 * a / 440 ≤ ramp s := by
        unfold ramp
        dsimp [switch] at hs
        linarith [le_of_not_ge hs]
      exact hbound.trans hgoal

end Erdos361.Row20
