module

public import Erdos361.UpperBound.Rows.Row16.G15Exterior
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row16.G15Retained
import Erdos361.UpperBound.Rows.Row16.G15TrimWindows
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T2.ActualHalfPair
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # G15 moving-window closure from the saturated quotient score -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row16

/-- The physical saturated-support score needed for the uniform reverse-pair bound. -/
def G15SaturatedCap {U : Ultrafilter ℕ} (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)), 7 ≤ e → Odd e → ¬ e ∣ 60 →
    b ≠ 0 → 0 ∈ C → 2 * C.card + 1 = e → b ∉ C + C →
    (∀ᶠ n : ℕ in U, (n : ZMod e) = b) → (∀ c ∈ C, LabelTail U S e c (1 - 2 * s)) →
    P s ≤ (2 * s - 1 / 6) / 7

private theorem g15_nearest_pair_allowance {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n : ℕ in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hex : (2 * s - 1 / 6) / 7 < P s)
    (hcuts : ∀ᶠ n : ℕ in U,
      let Y := (leastPositive (S n) : ℝ) / n
      3 * Y / 2 ≤ 4 * s - 1 ∧ 0 ≤ s - (g15TrimCount s Y : ℝ) * Y)
    (hcap : G15SaturatedCap (U := U) S P s) :
    G15PairAllowance (U := U) S (fun n => leastPositive (S n))
      (fun n => g15TrimCount s ((leastPositive (S n) : ℝ) / n)) (fun n => ⌊s * n⌋₊) := by
  classical
  intro δ hδ
  let x (n : ℕ) := leastPositive (S n)
  let k (n : ℕ) := g15TrimCount s ((x n : ℝ) / n)
  let T (n : ℕ) := ⌊s * n⌋₊
  let W (n i : ℕ) := T n - i * x n
  let V (n i : ℕ) := T n - (k n - 1 - i) * x n
  let Bad (n i : ℕ) := i < k n ∧ (1 / 2 + δ) * (x n : ℝ) <
    ((rowResidues (S n) (x n) (W n i)).card : ℝ) + (rowResidues (S n) (x n) (V n i)).card
  let Good (n : ℕ) :=
    ∀ i < k n, ((rowResidues (S n) (x n) (W n i)).card : ℝ) +
      (rowResidues (S n) (x n) (V n i)).card ≤ (1 / 2 + δ) * (x n : ℝ)
  change ∀ᶠ n in U, Good n
  rcases U.em Good with hGood | hBad
  · exact hGood
  have hb : ∀ᶠ n in U, ∃ i, Bad n i := hBad.mono fun n hn => by
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact ⟨i, (not_imp.mp hi).1, lt_of_not_ge (not_imp.mp hi).2⟩
  let I (n : ℕ) := Classical.epsilon (Bad n)
  have hi : ∀ᶠ n in U, Bad n (I n) := hb.mono fun _ h => Classical.epsilon_spec h
  have hB : ∀ᶠ n : ℕ in U, 2 * (W n (I n) + V n (I n)) + 1 ≤ n + x n ∧
      ((W n (I n) + V n (I n) : ℕ) : ℝ) - 3 * (x n : ℝ) / 2 ≤ (1 - 2 * s) * n := by
    filter_upwards [hS, hcuts, hi, hP.le_atTop (eventually_gt_atTop 0)] with n hS' hcut hI hn
    exact ((g15_nearest_pair_budget hn hS'.2 hcut.1 hcut.2).2 (I n) hI.1).2.2
  have hPeriod : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n :=
    hS.mono fun _ hn => ⟨hn.2, Row2.leastPositive_mem hn.2⟩
  obtain ⟨e, b, C, he, ho, hno, hb0, hC0, hcard, hmiss, htarget, htail⟩ :=
    T2.actual_halfPair_tail hP (hS.mono fun _ h => h.1) hδ hPeriod
      (hB.mono fun _ hn => hn.1) (hB.mono fun _ hn => by rw [← Nat.cast_add]; exact hn.2)
      (hi.mono fun _ h => h.2)
  exact (hex.not_ge (hcap e b C he ho hno hb0 hC0 hcard hmiss htarget htail)).elim

/-- A saturated-support bound implies the all-scale lower G15 cutoff strip. -/
theorem g15_lower_scaled_of_saturated {s : ℝ} (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 7 / 24)
    (hcap : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n : ℕ in U, 60 ∣ n) → G15SaturatedCap (U := U) S P s) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) 0 s := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ _ has hex
  by_cases ha : 1 / 15 ≤ a
  · exact hex.not_ge ((g15_lower_large_scaled hs₀ hs₁).profile_le hP hS ha has)
  have hsmall := hP.scale.eventually (gt_mem_nhds (lt_of_not_ge ha))
  have hpos := hS.mono fun _ hn => hn.2
  have h60 := hS.mono fun _ hn => hn.1
  have hcuts : ∀ᶠ n : ℕ in U,
      let Y := (leastPositive (S n) : ℝ) / n
      3 * Y / 2 ≤ 4 * s - 1 ∧ 0 ≤ s - (g15TrimCount s Y : ℝ) * Y := by
    filter_upwards [hsmall, hpos, hP.le_atTop (eventually_gt_atTop 0)] with n hn hx hN
    have hY : 0 < (leastPositive (S n) : ℝ) / n := div_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hN)
    have hA := (g15_nearest_lower hs₀ hs₁ hY hn.le).1
    exact ⟨by linarith only [hs₀, hn], by linarith only [hA]⟩
  have hpair := g15_nearest_pair_allowance hP hS hex hcuts (hcap U S P a hP h60)
  obtain ⟨A, hA₀, hA₁, hP₁⟩ := g15_nearest_trim_lower hP hs₀ hs₁ hpos
    (hsmall.mono fun _ hn => hn.le) hpair
  have hP₂ := g15_lower_retained_prefix hP h60 hs₀ hs₁ hA₀ hA₁ hex
  have hp := g15_lower_retained_comparison hs₀ hA₀ hA₁
  change P A ≤ Row17.prefixCap A at hP₂
  linarith only [hP₁, hP₂, hp, hex]

/-- A saturated-support bound implies the all-scale upper G15 cutoff strip. -/
theorem g15_upper_scaled_of_saturated {s : ℝ} (hs₀ : 7 / 24 ≤ s) (hs₁ : s ≤ 8 / 27)
    (hcap : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n : ℕ in U, 60 ∣ n) → G15SaturatedCap (U := U) S P s) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) 0 s := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ _ has hex
  by_cases ha : 17 / 200 ≤ a
  · exact hex.not_ge ((g15_upper_large_scaled hs₀ hs₁).profile_le hP hS ha has)
  have hsmall := hP.scale.eventually (gt_mem_nhds (lt_of_not_ge ha))
  have hpos := hS.mono fun _ hn => hn.2
  have h60 := hS.mono fun _ hn => hn.1
  have hcuts : ∀ᶠ n : ℕ in U,
      let Y := (leastPositive (S n) : ℝ) / n
      3 * Y / 2 ≤ 4 * s - 1 ∧ 0 ≤ s - (g15TrimCount s Y : ℝ) * Y := by
    filter_upwards [hsmall, hpos, hP.le_atTop (eventually_gt_atTop 0)] with n hn hx hN
    have hY : 0 < (leastPositive (S n) : ℝ) / n := div_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hN)
    have hA := (g15_nearest_upper hs₀ hs₁ hY hn.le).1
    exact ⟨by linarith only [hs₀, hn], by linarith only [hA]⟩
  have hpair := g15_nearest_pair_allowance hP hS hex hcuts (hcap U S P a hP h60)
  obtain ⟨A, hA₀, hA₁, hAe, hP₁⟩ := g15_nearest_trim_upper hP hs₀ hs₁ hpos
    (hsmall.mono fun _ hn => hn.le) hpair
  have hP₂ := g15_upper_retained_prefix hP h60 hs₀ hs₁ hA₀ hA₁ hex
  have hp := g15_upper_retained_comparison hA₀ hA₁ hAe
  change P A ≤ max (Row17.prefixCap A) (A / 14) at hP₂
  linarith only [hP₁, hP₂, hp, hex]

end Erdos361.Row16
