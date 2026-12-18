module

public import Erdos361.Exact.EighthRampRightFinite
public import Erdos361.Exact.SquareRootBound
public import Erdos361.Exact.EighthRampRightFloors
public import Erdos361.Exact.EighthRampRightTransfer
import Erdos361.Exact.FifthRiseProfile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # From the anchor equality to the two counts at the right endpoint -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

variable (hc : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
  EighthRampData U S P a (27 / 70) → 1 / 24 < a ∧ P (23 / 60) = 1 / 12)

include hc

/-- At a moving cutoff the order-five and order-eleven counts must
be compared separately in each column. -/
theorem eighth_ramp_right_moving_of_profile {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (27 / 70))) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      intervalMaximumSize (M n) n =
        max (M n - 3 * n / 10 + 5) (finalRampCount 11 3 (M n) n + 3) ∧
      intervalMaximumSize (n - M n - 1) n =
        max (n / 5 + 1) (finalRampCount 11 6 (n - M n - 1) n + 4) := by
  have hstable := eighth_ramp_stable (by norm_num) le_rfl hM
    (fun n A => 10 ^ 20 * (Ioc (n / 6) (n / 5) \ A).card ≤ n) (by
      intro U S P a A D hfull
      obtain ⟨ha, ht⟩ := hc D
      obtain ⟨r, h⟩ := eighth_ramp_right_data D ha ht
      exact eighth_ramp_right_band hM D hfull (fifth_rise_shape h))
  filter_upwards [hstable, eighth_ramp_room (by norm_num) le_rfl hM,
    eventually_ge_atTop (10 ^ 20)] with n h hr hn
  rintro ⟨hd, h11⟩
  exact eighth_ramp_right_finite hd h11 hn hr.1 hr.2 (h hd h11)

/-- The inclusive reflected endpoint uses the prefix ending one site earlier. -/
theorem eighth_ramp_right_mirror_of_profile {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (27 / 70))) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      intervalMaximumSize (n - M n) n =
        max (n / 5 + 1) (finalRampCount 11 6 (n - M n) n + 4) := by
  have hpos : ∀ᶠ n in atTop, 1 ≤ M n ∧ M n ≤ n := by
    filter_upwards [eighth_ramp_room (by norm_num) le_rfl hM, eventually_gt_atTop 0] with n h hn
    omega
  have hlim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) / n) atTop (𝓝 (27 / 70)) := by
    have h := hM.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hpos] with n hn
    rw [Nat.cast_sub hn.1, Nat.cast_one, sub_div]
  filter_upwards [eighth_ramp_right_moving_of_profile hc (M := fun n => M n - 1) hlim, hpos]
    with n h hn
  rintro ⟨hd, h11⟩
  simpa only [show n - (M n - 1) - 1 = n - M n by omega] using (h ⟨hd, h11⟩).2

/-- At the fixed floors the order-five count wins below and ties above. -/
theorem eighth_ramp_right_counts_of_profile :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      maximumSizeReal (27 / 70) n = 3 * n / 35 + 5 ∧
      maximumSizeReal (1 - 27 / 70) n = n / 5 + 1 := by
  have hM : Tendsto (fun n : ℕ => ((27 * n / 70 : ℕ) : ℝ) / n) atTop (𝓝 (27 / 70)) := by
    simpa using final_ratio_limit (i := 27) (j := 70) (by decide)
  filter_upwards [eighth_ramp_right_moving_of_profile hc hM, eighth_ramp_right_mirror_of_profile hc hM]
    with n h h'
  rintro ⟨hd, h11⟩
  have hlo := (h ⟨hd, h11⟩).1
  have hhi := h' ⟨hd, h11⟩
  obtain ⟨h₁, h₂⟩ := eighth_ramp_right_floors hd h11
  rw [show n - 27 * n / 70 = 43 * n / 70 by omega, h₂, max_self] at hhi
  rw [h₁] at hlo
  have hlow : ⌊(27 : ℝ) / 70 * n⌋₊ = 27 * n / 70 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (27 * n) 70
  have hhigh : ⌊(43 : ℝ) / 70 * n⌋₊ = 43 * n / 70 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (43 * n) 70
  rw [show (1 : ℝ) - 27 / 70 = 43 / 70 by norm_num]
  change intervalMaximumSize ⌊(27 : ℝ) / 70 * n⌋₊ n = 3 * n / 35 + 5 ∧
    intervalMaximumSize ⌊(43 : ℝ) / 70 * n⌋₊ n = n / 5 + 1
  rw [hlow, hhigh, hlo, hhi]
  omega

/-- Both fixed ratios have a single linear term with a constant remainder. -/
theorem square_root_eighth_ramp_right_of_profile :
    SquareRootBound (27 / 70) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) ∧
      SquareRootBound (1 - 27 / 70) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) := by
  constructor <;> apply square_root_of_linear (by norm_num)
  · refine ⟨{3 / 35}, 5, ?_⟩
    filter_upwards [eighth_ramp_right_counts_of_profile hc] with n h
    intro hd
    refine ⟨3 / 35, by simp, ?_⟩
    have h₁ : 35 * ((3 * n / 35 : ℕ) : ℝ) = 3 * n := by
      exact_mod_cast (show 35 * (3 * n / 35) = 3 * n by omega)
    rw [(h hd).1, Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨{1 / 5}, 1, ?_⟩
    filter_upwards [eighth_ramp_right_counts_of_profile hc] with n h
    intro hd
    refine ⟨1 / 5, by simp, ?_⟩
    have h₁ : 5 * ((n / 5 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 5 * (n / 5) = n by omega)
    rw [(h hd).2, Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
