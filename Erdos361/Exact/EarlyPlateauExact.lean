module

public import Erdos361.Exact.EarlyPlateauTransfer
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.EarlyPlateauFinite
import Erdos361.Exact.EarlyPlateauProfile
import Erdos361.Exact.FirstPlateauEdges
import Erdos361.Exact.FinalTransfer
import all Erdos361.Exact.FifthIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact counts on the first plateau through 31/120 -/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

/-- For moving cutoffs the order-seven construction competes at
the endpoint when seven does not divide the target. -/
theorem early_plateau_moving {s : ℝ} {M : ℕ → ℕ} (hl : 1 / 4 < s) (hu : s ≤ 31 / 120)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n →
      intervalMaximumSize (M n) n =
        (if s = 31 / 120 ∧ ¬ 7 ∣ n then max (n / 20 + 4) (sevenCount (M n) n + 3)
         else n / 20 + 4) ∧
      intervalMaximumSize (n - M n - 1) n =
        (if s = 31 / 120 ∧ ¬ 7 ∣ n then
          max (n / 2 - M n + n / 20 + 1) (n / 2 - M n + sevenCount (M n) n + 1)
         else n / 2 - M n + n / 20 + 1) := by
  filter_upwards [early_plateau_stable hl hu (early_plateau_profile hl hu) hM,
    early_plateau_room hl hu hM, eventually_ge_atTop (10 ^ 12)] with n h hr hn
  exact fun hd => early_plateau_finite hd hn hr.1 hr.2 (h hd)

/-- At the last integral cutoff the order-seven candidate cannot
improve either count. Trimming from that cutoff makes the bounds
uniform on the whole plateau. -/
theorem early_plateau_interval :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n → ∀ N : ℕ, n / 4 ≤ N → 120 * N ≤ 31 * n →
      intervalMaximumSize N n = n / 20 + 4 ∧
      intervalMaximumSize (n - N - 1) n = n / 2 - N + n / 20 + 1 := by
  have hM : Tendsto (fun n : ℕ => ((31 * n / 120 : ℕ) : ℝ) / n) atTop (𝓝 (31 / 120)) := by
    simpa using final_ratio_limit (i := 31) (j := 120) (by decide)
  filter_upwards [early_plateau_moving (by norm_num) le_rfl hM, eventually_ge_atTop (10 ^ 12)]
    with n h hn
  intro hd N hl hu
  obtain ⟨hlo, hhi⟩ := first_plateau_lower hd hn hl (by omega)
  have ht := fifth_trim (n := n) (M := N) (N := 31 * n / 120)
  have ht' := fifth_trim (n := n) (M := n - N - 1) (N := n - 31 * n / 120 - 1)
  have he : sevenCount (31 * n / 120) n ≤ n / 20 := by
    unfold sevenCount
    omega
  have he₁ : sevenCount (31 * n / 120) n + 3 ≤ n / 20 + 4 :=
    Nat.add_le_add he (by decide)
  have he₂ : n / 2 - 31 * n / 120 + sevenCount (31 * n / 120) n + 1 ≤
      n / 2 - 31 * n / 120 + n / 20 + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_left he _) _
  obtain ⟨h₁, h₂⟩ := h hd
  simp only [max_eq_left he₁, max_eq_left he₂, ite_self] at h₁ h₂
  rw [h₁] at ht
  rw [h₂] at ht'
  exact ⟨le_antisymm (by omega) hlo, le_antisymm (by omega) hhi⟩

/-- The lower count is constant. The reflected count uses the strict
rounding of the shorter prefix. -/
theorem early_plateau_real {s : ℝ} (hl : 1 / 4 < s) (hu : s ≤ 31 / 120) :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n →
      maximumSizeReal s n = n / 20 + 4 ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + n / 20 + 1 := by
  filter_upwards [early_plateau_interval, eventually_gt_atTop 0] with n h hn
  intro hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl' := mul_lt_mul_of_pos_right hl hn'
  have hu' := mul_le_mul_of_nonneg_right hu hn'.le
  have h₁ : n < 4 * ⌊s * n⌋₊ + 4 := by
    exact_mod_cast (show (n : ℝ) < 4 * (⌊s * n⌋₊ : ℝ) + 4 by
      linarith [Nat.lt_floor_add_one (s * n)])
  have h₂ : 120 * ⌊s * n⌋₊ ≤ 31 * n := by
    exact_mod_cast (show 120 * (⌊s * n⌋₊ : ℝ) ≤ 31 * n by
      linarith [Nat.floor_le (mul_nonneg (by linarith : 0 ≤ s) hn'.le)])
  have h₃ : 4 * ⌊(1 - s) * n⌋₊ < 3 * n := by
    exact_mod_cast (show 4 * (⌊(1 - s) * n⌋₊ : ℝ) < 3 * n by
      linarith [Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1 - s) hn'.le)])
  have h₄ : 89 * n ≤ 120 * ⌊(1 - s) * n⌋₊ + 120 := by
    exact_mod_cast (show 89 * (n : ℝ) ≤ 120 * (⌊(1 - s) * n⌋₊ : ℝ) + 120 by
      linarith [Nat.lt_floor_add_one ((1 - s) * n)])
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  have hh := (h hd N (by unfold N; omega) (by unfold N; omega)).2
  rw [show n - N - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at hh
  exact ⟨(h hd _ (by omega) h₂).1, hh⟩

/-- Both counts differ from their linear terms by a bounded amount. -/
theorem square_root_early_plateau {s : ℝ} (hl : 1 / 4 < s) (hu : s ≤ 31 / 120) :
    SquareRootBound s (fun n => 60 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 60 ∣ n) := by
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{1 / 20}, 4, ?_⟩
    filter_upwards [early_plateau_real hl hu] with n h
    intro hd
    refine ⟨1 / 20, by simp, ?_⟩
    have h₁ : 20 * ((n / 20 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 20 * (n / 20) = n by omega)
    rw [(h hd).1, Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨{11 / 20 - s}, 3, ?_⟩
    filter_upwards [early_plateau_real hl hu] with n h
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
      linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)]
    have he : 20 * ((n / 2 - N + n / 20 + 1 : ℕ) : ℝ) + 20 * N = 11 * n + 20 := by
      exact_mod_cast (show 20 * (n / 2 - N + n / 20 + 1) + 20 * N = 11 * n + 20 by unfold N; omega)
    rw [(h hd).2]
    exact abs_le.mpr ⟨by linarith only [hhi, he], by linarith only [hlo, he]⟩

end Erdos361.Reciprocal
