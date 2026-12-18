module

public import Erdos361.Exact.FirstPlateauTransfer
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.FirstPlateauFinite
import Mathlib.Tactic.Linarith

/-! # Both counts on the plateau above one quarter -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The same prefix controls the count at each moving endpoint. -/
theorem first_plateau_exact_of_exclusion {s : ℝ} (hl : 1 / 4 < s) (hu : s < 79 / 280)
    (hc : FirstPlateauExclusion) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n →
      intervalMaximumSize (M n) n = n / 20 + 4 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + n / 20 + 1 := by
  filter_upwards [first_plateau_stable hl hu hc hM (10 ^ 9), first_plateau_room hl hu hM,
    eventually_ge_atTop (10 ^ 12)] with n h hr hn
  exact fun hd => first_plateau_finite ((by decide : 60 ∣ 420).trans hd) hn hr.1 hr.2 (h hd)

/-- The lower count is constant. The reflected count uses the strict
rounding of the shorter prefix. -/
theorem first_plateau_real_of_exclusion {s : ℝ} (hl : 1 / 4 < s) (hu : s < 79 / 280)
    (hc : FirstPlateauExclusion) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      maximumSizeReal s n = n / 20 + 4 ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + n / 20 + 1 := by
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [N, sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (by linarith : 0 ≤ 1 - s) (by linarith) n
  filter_upwards [first_plateau_exact_of_exclusion hl hu hc hM, first_plateau_exact_of_exclusion hl hu hc hN,
    eventually_gt_atTop 0] with n hlow hhigh hn
  intro hd
  have hlt : ⌊(1 - s) * n⌋₊ < n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact (Nat.floor_lt' hn.ne').mpr
      (by simpa using mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn')
  have hh := (hhigh hd).2
  rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at hh
  exact ⟨(hlow hd).1, hh⟩

/-- The two linear terms have slopes one twentieth and eleven twentieths
minus the smaller cutoff, respectively. -/
theorem square_root_first_plateau_of_exclusion {s : ℝ} (hl : 1 / 4 < s) (hu : s < 79 / 280)
    (hc : FirstPlateauExclusion) :
    SquareRootBound s (fun n => 420 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 420 ∣ n) := by
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{1 / 20}, 4, ?_⟩
    filter_upwards [first_plateau_real_of_exclusion hl hu hc] with n h
    intro hd
    refine ⟨1 / 20, by simp, ?_⟩
    have h₁ : 20 * ((n / 20 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 20 * (n / 20) = n by omega)
    rw [(h hd).1, Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨{11 / 20 - s}, 4, ?_⟩
    filter_upwards [first_plateau_real_of_exclusion hl hu hc] with n h
    intro hd
    refine ⟨11 / 20 - s, by simp, ?_⟩
    let N := n - ⌊(1 - s) * n⌋₊ - 1
    have hN := Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
    rw [sub_sub_cancel] at hN
    change |(N : ℝ) - s * n| ≤ 2 at hN
    obtain ⟨hlo, hhi⟩ := abs_le.mp hN
    have hle : n / 2 ≤ ⌊(1 - s) * n⌋₊ := by
      rw [← Nat.floor_div_eq_div (K := ℝ) n 2]
      apply Nat.floor_le_floor
      push_cast
      linarith [mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)]
    have he : 20 * ((n / 2 - N + n / 20 + 1 : ℕ) : ℝ) + 20 * N = 11 * n + 20 := by
      exact_mod_cast (show 20 * (n / 2 - N + n / 20 + 1) + 20 * N = 11 * n + 20 by unfold N; omega)
    rw [(h hd).2]
    exact abs_le.mpr ⟨by linarith only [hhi, he], by linarith only [hlo, he]⟩

end Erdos361.Reciprocal
