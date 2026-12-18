module

public import Erdos361.Exact.ThirdPlateauTransfer
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.ThirdPlateauCount
import Mathlib.Tactic.Linarith

/-! # Both counts on the plateau above one third -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The same prefix controls the count at each moving endpoint. -/
theorem third_plateau_exact {s : ℝ} (hl : 1 / 3 < s) (hu : s < 13 / 36)
    (hc : ThirdPlateauProfile s) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n →
      intervalMaximumSize (M n) n = n / 12 + 3 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + n / 12 + 2 := by
  filter_upwards [third_plateau_stable hl hu hc hM 1000000, third_plateau_room hl hu hM,
    eventually_ge_atTop 1000000] with n h hr hn
  exact fun hd => third_plateau_finite hd hn hr.1 hr.2 (h hd)

/-- The lower count is constant. The reflected count uses the strict
rounding of the shorter prefix. -/
theorem third_plateau_real {s : ℝ} (hl : 1 / 3 < s) (hu : s < 13 / 36)
    (hc : ThirdPlateauProfile s) :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n →
      maximumSizeReal s n = n / 12 + 3 ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + n / 12 + 2 := by
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [N, sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (by linarith : 0 ≤ 1 - s) (by linarith) n
  filter_upwards [third_plateau_exact hl hu hc hM, third_plateau_exact hl hu hc hN,
    third_plateau_room hl hu hN] with n hlow hhigh hr
  intro hd
  have hh := (hhigh hd).2
  rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N at *; omega] at hh
  exact ⟨(hlow hd).1, hh⟩

/-- The two linear terms have slopes one twelfth and seven twelfths
minus the smaller cutoff, respectively. -/
theorem square_root_third_plateau {s : ℝ} (hl : 1 / 3 < s) (hu : s < 13 / 36)
    (hc : ThirdPlateauProfile s) :
    SquareRootBound s (fun n => 60 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 60 ∣ n) := by
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{1 / 12}, 3, ?_⟩
    filter_upwards [third_plateau_real hl hu hc] with n h
    intro hd
    refine ⟨1 / 12, by simp, ?_⟩
    have h₁ : 12 * ((n / 12 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 12 * (n / 12) = n by omega)
    rw [(h hd).1, Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨{7 / 12 - s}, 4, ?_⟩
    filter_upwards [third_plateau_real hl hu hc] with n h
    intro hd
    refine ⟨7 / 12 - s, by simp, ?_⟩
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
    have he : 12 * ((n / 2 - N + n / 12 + 2 : ℕ) : ℝ) + 12 * N = 7 * n + 24 := by
      exact_mod_cast (show 12 * (n / 2 - N + n / 12 + 2) + 12 * N = 7 * n + 24 by unfold N; omega)
    rw [(h hd).2]
    exact abs_le.mpr ⟨by linarith only [hhi, he], by linarith only [hlo, he]⟩

end Erdos361.Reciprocal
