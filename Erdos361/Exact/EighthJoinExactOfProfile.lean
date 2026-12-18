module

public import Erdos361.Exact.EighthJoinTransfer
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.EighthJoinFinite
import Erdos361.Exact.FinalTransfer
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counts at the switch to the order-five rise -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable (hc : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
  EighthJoinData U S P a → EighthJoinShape U S P)

include hc

/-- The plateau and the rise contribute one candidate in each column. -/
theorem eighth_join_moving_of_profile {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (23 / 60))) :
    ∀ᶠ n in atTop, 4620 ∣ n →
      intervalMaximumSize (M n) n = max (n / 12 + 3) (M n - 3 * n / 10 + 5) ∧
      intervalMaximumSize (n - M n - 1) n = max (n / 2 - M n + n / 12 + 2) (n / 5 + 1) := by
  filter_upwards [eighth_join_stable hc hM (10 ^ 30), eighth_join_room hM,
    eventually_ge_atTop (10 ^ 30)] with n h hr hn
  exact fun hd => eighth_join_finite hd hn hr.1 hr.2 (h hd)

/-- At the fixed cutoffs the order-five bands win below, while
the interval above one quarter wins in the reflected column. -/
theorem eighth_join_real_of_profile :
    ∀ᶠ n : ℕ in atTop, 4620 ∣ n →
      maximumSizeReal (23 / 60) n = n / 12 + 5 ∧
      maximumSizeReal (37 / 60) n = n / 5 + 3 := by
  have hfloor (i n : ℕ) : ⌊(i : ℝ) / 60 * n⌋₊ = i * n / 60 := by
    rw [div_mul_eq_mul_div, ← Nat.cast_mul]
    simpa using Nat.floor_div_eq_div (K := ℝ) (i * n) 60
  have hM : Tendsto (fun n : ℕ => ((23 * n / 60 : ℕ) : ℝ) / n) atTop (𝓝 (23 / 60)) := by
    simpa using final_ratio_limit (i := 23) (j := 60) (by decide)
  have hN : Tendsto (fun n : ℕ => ((n - 37 * n / 60 - 1 : ℕ) : ℝ) / n) atTop (𝓝 (23 / 60)) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    have h := Shared.abs_reflectedCutoff_sub_le (by norm_num : (0 : ℝ) ≤ 37 / 60) (by norm_num) n
    rw [show ⌊(37 : ℝ) / 60 * n⌋₊ = 37 * n / 60 by simpa using hfloor 37 n,
      show (1 : ℝ) - 37 / 60 = 23 / 60 by norm_num] at h
    exact h
  filter_upwards [eighth_join_moving_of_profile hc hM, eighth_join_moving_of_profile hc hN,
    eventually_ge_atTop 60] with n h₁ h₂ hn
  intro hd
  have hhigh := (h₂ hd).2
  rw [show n - (n - 37 * n / 60 - 1) - 1 = 37 * n / 60 by omega] at hhigh
  change intervalMaximumSize ⌊(23 : ℝ) / 60 * n⌋₊ n = _ ∧
    intervalMaximumSize ⌊(37 : ℝ) / 60 * n⌋₊ n = _
  rw [show ⌊(23 : ℝ) / 60 * n⌋₊ = 23 * n / 60 by simpa using hfloor 23 n,
    show ⌊(37 : ℝ) / 60 * n⌋₊ = 37 * n / 60 by simpa using hfloor 37 n, (h₁ hd).1, hhigh]
  omega

/-- Both columns have bounded error from their linear terms. -/
theorem square_root_eighth_join_of_profile :
    SquareRootBound (23 / 60) (fun n => 4620 ∣ n) ∧
    SquareRootBound (37 / 60) (fun n => 4620 ∣ n) := by
  constructor <;> apply square_root_of_linear (by norm_num)
  · refine ⟨{1 / 12}, 5, ?_⟩
    filter_upwards [eighth_join_real_of_profile hc] with n h
    intro hd
    refine ⟨1 / 12, by simp, ?_⟩
    have h₁ : 12 * ((n / 12 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 12 * (n / 12) = n by omega)
    rw [(h hd).1, Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨{1 / 5}, 3, ?_⟩
    filter_upwards [eighth_join_real_of_profile hc] with n h
    intro hd
    refine ⟨1 / 5, by simp, ?_⟩
    have h₁ : 5 * ((n / 5 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 5 * (n / 5) = n by omega)
    rw [(h hd).2, Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
