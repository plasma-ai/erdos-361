module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row20.Main
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Rows.Row19.Small
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Row 1 at vanishing and small minimum scales

The Row 19 and Row 20 ramps have the same slope. Choose an actual period so that
three or four windows on the left and one on the right connect the cutoff to these
ramps. Monotonicity of the window mass then compares the left windows with the right
one. A rounded multiple of the least member works at scale zero, and fixed multiples
cover the next intervals.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row1

open Shared

/-- Rounding a target period down to a multiple of the minimum loses at most the minimum scale. -/
private theorem exists_period_below_one_fiftySixth {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hx : ∀ᶠ n in U, 0 < leastPositive (S n))
    (ha : a ≤ 1 / 336) :
    ∃ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y ∧ 1 / 56 - a ≤ Y ∧ Y ≤ 1 / 56 := by
  let x (n : ℕ) := leastPositive (S n)
  let y (n : ℕ) := (n / 56 / x n) * x n
  have hpos := hP.le_atTop (eventually_gt_atTop 0)
  have hyLe (n : ℕ) : y n ≤ n / 56 := Nat.div_mul_le_self _ _
  have hquot (n : ℕ) : ((n / 56 : ℕ) : ℝ) * 56 ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n 56
  have hT : Tendsto (fun n => ((n / 56 : ℕ) : ℝ) / n) U (𝓝 (1 / 56)) := by
    refine tendsto_div_of_abs_sub_le (K := 1) hP.le_atTop (Eventually.of_forall fun n => ?_)
    have hdiv := Nat.div_add_mod n 56
    have hmod := Nat.mod_lt n (by decide : 0 < (56 : ℕ))
    have hrem : n < n / 56 * 56 + 56 := by omega
    have hrem' : (n : ℝ) < ((n / 56 : ℕ) : ℝ) * 56 + 56 := by exact_mod_cast hrem
    rw [abs_le]
    constructor <;> linarith [hquot n]
  obtain ⟨Y, -, hYhi, hY⟩ := boundedTendsto U (fun n => (y n : ℝ) / n) 0 (1 / 56) (by
    filter_upwards [hpos] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨by positivity, (div_le_iff₀ hn').mpr ?_⟩
    have hy' : (y n : ℝ) ≤ ((n / 56 : ℕ) : ℝ) := Nat.cast_le.mpr (hyLe n)
    linarith [hquot n])
  have hYlo : 1 / 56 - a ≤ Y := by
    refine le_of_tendsto_of_tendsto (hT.sub hP.scale) hY ?_
    filter_upwards [hx] with n hn
    have hdiv := Nat.div_add_mod (n / 56) (x n)
    have hrem := Nat.mod_lt (n / 56) (show 0 < x n from hn)
    have hcover : n / 56 ≤ y n + x n := by
      dsimp only [y]
      rw [Nat.mul_comm (n / 56 / x n) (x n)]
      omega
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by
      have hcover' : ((n / 56 : ℕ) : ℝ) ≤ (y n : ℝ) + x n := by exact_mod_cast hcover
      linarith) (Nat.cast_nonneg n)
  refine ⟨y, Y, ⟨Eventually.of_forall fun n => ?_, hY, by linarith⟩, hYlo, hYhi⟩
  simpa only [y, Nat.nsmul_eq_mul] using (S n).nsmul_mem (leastPositive_mem (S n)) (n / 56 / x n)

private theorem precede_windows {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y s : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hy : IsActualPeriod U S y Y) (k : ℕ) :
    P s - P (s - k * Y) ≤ k * windowMass P Y (s + Y) := by
  have hmono := (windowMassBounds (U : Filter ℕ) S P y Y hP.toIsProfile hy).1
  induction k with
  | zero => simp
  | succ k ih =>
    have hcut : s - (k : ℝ) * Y ≤ s + Y := by
      linarith [mul_nonneg (Nat.cast_nonneg k) hy.pos.le, hy.pos]
    have hnext := hmono hcut
    unfold windowMass at hnext ih ⊢
    rw [Nat.cast_succ, show s - ((k : ℝ) + 1) * Y = (s - (k : ℝ) * Y) - Y by ring,
      add_mul, one_mul]
    linarith only [ih, hnext]

private theorem le_of_ramp_windows {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y v : ℝ} {y : ℕ → ℕ} {k : ℕ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 50) (hy : IsActualPeriod U S y Y)
    (ht₀ : 2 / 9 ≤ 79 / 280 - k * Y) (ht₁ : 79 / 280 - k * Y ≤ 19 / 80)
    (hv₀ : 83 / 280 ≤ v) (hv₁ : v ≤ 3 / 10) (hv : 79 / 280 + Y ≤ v)
    (hscore : Row19.ramp (79 / 280 - k * Y) + k * (Row20.ramp v - 1 / 20) ≤ 1 / 20) :
    P (79 / 280) ≤ 1 / 20 := by
  by_contra! hex
  have hLo := (Row19.scaled_small ht₀ ht₁).profile_le hP hS ha ha'
  have hright := Row20.scaled_all (s := v) (by simpa only [Row20.left] using hv₀)
    (by simpa only [Row20.right] using hv₁)
  have hHi := hright.profile_le hP hS ha (by linarith)
  have htail : windowMass P Y (79 / 280 + Y) ≤ Row20.ramp v - 1 / 20 := by
    unfold windowMass
    rw [add_sub_cancel_right]
    linarith [profile_monotone hP.toIsProfile hv]
  have hprefix := precede_windows (s := 79 / 280) hP hy k
  linarith only [hLo, hprefix, mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg k), hscore, hex]

private theorem le_of_three_windows {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 50) (hy : IsActualPeriod U S y Y)
    (hYlo : 5 / 336 ≤ Y) (hYhi : Y ≤ 1 / 56) : P (79 / 280) ≤ 1 / 20 := by
  refine le_of_ramp_windows (k := 3) (v := 79 / 280 + Y) hP hS ha ha' hy
    (by norm_num; linarith) (by norm_num; linarith) (by linarith) (by linarith) le_rfl ?_
  norm_num [Row19.ramp, Row20.ramp]
  linarith

private theorem le_of_four_windows {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 50) (hy : IsActualPeriod U S y Y)
    (hYlo : 43 / 3360 ≤ Y) (hYhi : Y ≤ 151 / 10080) : P (79 / 280) ≤ 1 / 20 := by
  rcases le_or_gt (79 / 280 + Y) (83 / 280) with h | h
  · refine le_of_ramp_windows (k := 4) (v := 83 / 280) hP hS ha ha' hy
      (by norm_num; linarith) (by norm_num; linarith) le_rfl (by norm_num) h ?_
    norm_num [Row19.ramp, Row20.ramp]
    linarith
  · refine le_of_ramp_windows (k := 4) (v := 79 / 280 + Y) hP hS ha ha' hy
      (by norm_num; linarith) (by norm_num; linarith) h.le (by linarith) le_rfl ?_
    norm_num [Row19.ramp, Row20.ramp]
    linarith

/-- The first contiguous scale interval of Row 1, including scale zero. -/
theorem scaled_vanishing : ScaledPrefixBound 420 (79 / 280) (1 / 20) 0 (1 / 168) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS ha _ ha' hex => ?_
  have hsmall : a ≤ 1 / 50 := ha'.trans (by norm_num)
  have three {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y) (hlo : 5 / 336 ≤ Y)
      (hhi : Y ≤ 1 / 56) : False :=
    hex.not_ge (le_of_three_windows hP hS ha hsmall hy hlo hhi)
  have four {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y) (hlo : 43 / 3360 ≤ Y)
      (hhi : Y ≤ 151 / 10080) : False :=
    hex.not_ge (le_of_four_windows hP hS ha hsmall hy hlo hhi)
  rcases le_or_gt a (1 / 336) with h | h
  · obtain ⟨y, Y, hy, hlo, hhi⟩ :=
      exists_period_below_one_fiftySixth hP (hS.mono fun _ h => h.2) h
    exact three hy (by linarith) hhi
  have period (j : ℕ) (hj : 0 < j) :
      IsActualPeriod U S (fun n => j * leastPositive (S n)) (j * a) := by
    refine ⟨Eventually.of_forall fun n => ?_, ?_, mul_pos (Nat.cast_pos.mpr hj) (by linarith)⟩
    · simpa only [Nat.nsmul_eq_mul] using (S n).nsmul_mem (leastPositive_mem (S n)) j
    · simpa only [Nat.cast_mul, mul_div_assoc] using hP.scale.const_mul (j : ℝ)
  rcases le_or_gt a (1 / 280) with hnext | hnext
  · exact three (period 5 (by decide)) (by norm_num; linarith) (by norm_num; linarith)
  rcases le_or_gt a (151 / 40320) with hnext' | hnext'
  · exact four (period 4 (by decide)) (by norm_num; linarith) (by norm_num; linarith)
  rcases le_or_gt a (1 / 224) with hmiddle | hmiddle
  · exact three (period 4 (by decide)) (by norm_num; linarith) (by norm_num; linarith)
  rcases le_or_gt a (151 / 30240) with hlast | hlast
  · exact four (period 3 (by decide)) (by norm_num; linarith) (by norm_num; linarith)
  exact three (period 3 (by decide)) (by norm_num; linarith) (by norm_num; linarith)

/-- The site bound above the Row 20 endpoint extends the three-window range. -/
theorem scaled_vanishing_extension :
    ScaledPrefixBound 420 (79 / 280) (1 / 20) (1 / 168) (31 / 5040) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS ha hlo hhi hex => ?_
  have hy : IsActualPeriod U S (fun n => 3 * leastPositive (S n)) (3 * a) := by
    refine ⟨Eventually.of_forall fun n => ?_, ?_, by linarith only [hlo]⟩
    · simpa only [Nat.nsmul_eq_mul] using (S n).nsmul_mem (leastPositive_mem (S n)) 3
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hP.scale.const_mul (3 : ℝ)
  have hleft := (Row19.scaled_small (s := 79 / 280 - 3 * (3 * a))
    (by linarith only [hhi]) (by linarith only [hlo])).profile_le hP hS ha (by linarith only [hhi])
  have hright := (Row20.scaled_all (s := 3 / 10) (by norm_num [Row20.left])
    (by norm_num [Row20.right])).profile_le hP hS ha (by linarith only [hhi])
  have hsite := profile_sub_le hP.toIsProfile (show (3 / 10 : ℝ) ≤ 79 / 280 + 3 * a by
    linarith only [hlo])
  have hwindow := precede_windows (s := 79 / 280) hP hy 3
  unfold windowMass at hwindow
  rw [add_sub_cancel_right] at hwindow
  norm_num [Row19.ramp, Row20.ramp] at hleft hright hwindow
  exact hex.not_ge (by linarith only [hleft, hright, hwindow, hsite, hhi])

end Erdos361.Row1
