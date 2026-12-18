module

public import Erdos361.Exact.EighthRampLeftFinite
public import Erdos361.Exact.EighthRampLeftFloors
public import Erdos361.Exact.SquareRootBound
public import Erdos361.Exact.EighthRampLeftTransfer
import Erdos361.Exact.EighthPlateauProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # From the anchor equality to the two counts at the left endpoint -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable (hc : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
  EighthRampData U S P a (91 / 240) → 1 / 24 < a ∧ P (23 / 60) = 1 / 12)

include hc

/-- A moving cutoff may favor either construction. Outside the
progression case the anchor equality gives a gap to 23/60. -/
theorem eighth_ramp_left_moving_of_profile {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (91 / 240))) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      intervalMaximumSize (M n) n = max (n / 12 + 3) (finalRampCount 11 3 (M n) n + 3) ∧
      intervalMaximumSize (n - M n - 1) n =
        max (n / 2 - M n + n / 12 + 2) (finalRampCount 11 6 (n - M n - 1) n + 4) := by
  have hc := eighth_ramp_left_stable hM (by
    intro U S P a D
    obtain ⟨ha, ht⟩ := hc D
    exact eighth_plateau_profile (U := U) (S := S) (a := a) (s := 91 / 240)
      ⟨D.hP, D.hD.and D.hx, by norm_num, by norm_num, by linarith, by linarith [D.hm],
        23 / 60, by norm_num, ht⟩)
  filter_upwards [hc, eighth_ramp_room le_rfl (by norm_num) hM, eventually_ge_atTop (10 ^ 10)]
    with n h hr hn
  rintro ⟨hd, h11⟩
  exact eighth_ramp_left_finite hd h11 hn hr.1 hr.2 (h hd h11)

omit hc in
private theorem eighth_ramp_left_floor (i n : ℕ) :
    ⌊(i : ℝ) / 240 * n⌋₊ = i * n / 240 := by
  rw [div_mul_eq_mul_div, ← Nat.cast_mul]
  simpa using Nat.floor_div_eq_div (K := ℝ) (i * n) 240

/-- The plateau wins at both fixed cutoffs, with a strict prefix
in the reflected column. -/
theorem eighth_ramp_left_counts_of_profile :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      maximumSizeReal (91 / 240) n = n / 12 + 3 ∧
      let N := n - ⌊(1 - 91 / 240 : ℝ) * n⌋₊ - 1
      maximumSizeReal (1 - 91 / 240) n = n / 2 - N + n / 12 + 2 := by
  let N (n : ℕ) := n - ⌊(1 - 91 / 240 : ℝ) * n⌋₊ - 1
  have hM : Tendsto (fun n : ℕ => ((91 * n / 240 : ℕ) : ℝ) / n) atTop (𝓝 (91 / 240)) := by
    simpa using final_ratio_limit (i := 91) (j := 240) (by decide)
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (91 / 240)) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [N, sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (by norm_num : (0 : ℝ) ≤ 1 - 91 / 240) (by norm_num) n
  filter_upwards [eighth_ramp_left_moving_of_profile hc hM, eighth_ramp_left_moving_of_profile hc hN,
    eventually_gt_atTop 0] with n hlow hhigh hn
  rintro ⟨hd, h11⟩
  have h₁ := (hlow ⟨hd, h11⟩).1
  have h₂ := (hhigh ⟨hd, h11⟩).2
  obtain ⟨hl, hu⟩ := eighth_ramp_left_compare hd h11
  have h₉₁ : ⌊(91 / 240 : ℝ) * n⌋₊ = 91 * n / 240 := by
    simpa using eighth_ramp_left_floor 91 n
  have h₁₄₉ : ⌊(1 - 91 / 240 : ℝ) * n⌋₊ = 149 * n / 240 := by
    rw [show (1 : ℝ) - 91 / 240 = 149 / 240 by norm_num]
    simpa using eighth_ramp_left_floor 149 n
  unfold N at h₂
  rw [h₁₄₉, show n - (n - 149 * n / 240 - 1) - 1 = 149 * n / 240 by omega,
    max_eq_left hu.le] at h₂
  rw [max_eq_left hl.le] at h₁
  unfold maximumSizeReal
  rw [h₉₁, h₁₄₉]
  exact ⟨h₁, h₂⟩

/-- The two linear counts have error at most three. -/
theorem square_root_eighth_ramp_left_of_profile :
    SquareRootBound (91 / 240) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) ∧
      SquareRootBound (1 - 91 / 240) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) := by
  constructor <;> apply square_root_of_linear (by norm_num)
  · refine ⟨{1 / 12}, 3, ?_⟩
    filter_upwards [eighth_ramp_left_counts_of_profile hc] with n h
    intro hd
    refine ⟨1 / 12, by simp, ?_⟩
    have he : 12 * ((n / 12 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 12 * (n / 12) = n by omega)
    rw [(h hd).1, Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨{49 / 240}, 3, ?_⟩
    filter_upwards [eighth_ramp_left_counts_of_profile hc] with n h
    intro hd
    refine ⟨49 / 240, by simp, ?_⟩
    rw [(h hd).2, show (1 : ℝ) - 91 / 240 = 149 / 240 by norm_num,
      show ⌊(149 / 240 : ℝ) * n⌋₊ = 149 * n / 240 by simpa using eighth_ramp_left_floor 149 n]
    let F := n / 2 - (n - 149 * n / 240 - 1) + n / 12 + 2
    have he : 49 * (n : ℝ) ≤ 240 * F ∧ 240 * (F : ℝ) ≤ 49 * n + 720 := by
      exact_mod_cast (show 49 * n ≤ 240 * F ∧ 240 * F ≤ 49 * n + 720 by unfold F; omega)
    exact abs_le.mpr ⟨by linarith [he.1], by linarith [he.2]⟩

end Erdos361.Reciprocal
