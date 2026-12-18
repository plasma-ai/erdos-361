module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Limiting mass in the one- and two-window ranges -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row13

/-- Along an ultrafilter, a natural-valued index is eventually fixed or tends to infinity. -/
theorem eventually_const_or_tendsto_atTop (U : Ultrafilter ℕ) (e : ℕ → ℕ) :
    (∃ k : ℕ, ∀ᶠ n in U, e n = k) ∨ Tendsto e U atTop := by
  by_cases h : ∃ B : ℕ, ∀ᶠ n in U, e n ≤ B
  · obtain ⟨B, hB⟩ := h
    obtain ⟨k, -, hk⟩ := Shared.boundedEventuallyConst U e B hB
    exact Or.inl ⟨k, hk⟩
  · right
    refine tendsto_atTop.mpr fun B => ?_
    exact (Ultrafilter.eventually_not.mpr fun hB => h ⟨B, hB⟩).mono fun _ hn => (lt_of_not_ge hn).le

/-- The quotient rank bound loses only its `1/e` term when the index tends to infinity. -/
theorem mass_le_of_unbounded_index {U : Ultrafilter ℕ} {Q x e : ℕ → ℕ} {m a L : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hm : Tendsto (fun n => (Q n : ℝ) / n) U (𝓝 m))
    (ha : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a)) (he : Tendsto e U atTop)
    (h : ∀ᶠ n in U, 0 < e n ∧ 3 * (e n : ℝ) * Q n ≤ L * (e n + 1 : ℝ) * x n) :
    m ≤ L * a / 3 := by
  have hrecip : Tendsto (fun n => (1 : ℝ) / e n) U (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp he
  have hlim : Tendsto (fun n => (x n : ℝ) / n * (L * (1 + 1 / (e n : ℝ)) / 3)) U
      (𝓝 (L * a / 3)) := by
    convert ha.mul (((hrecip.const_add 1).const_mul L).div_const 3) using 1
    simp only [add_zero, mul_one, mul_div_assoc', mul_comm]
  apply le_of_tendsto_of_tendsto hm hlim
  filter_upwards [h, hU (eventually_gt_atTop 0)] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have he' : (0 : ℝ) < e n := Nat.cast_pos.mpr hn.1
  calc (Q n : ℝ) / n ≤ (L * (e n + 1 : ℝ) * x n / (3 * e n)) / n := by
        apply div_le_div_of_nonneg_right _ hn'.le
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith only [hn.2]
    _ = _ := by field_simp

/-- After taking the limit at fixed index, the order-seven and higher-order rank bounds
both imply the quarter bound in the two-window range. -/
theorem two_window_rank_bound {e i j : ℕ} {a s m : ℝ} (he : 7 ≤ e)
    (hle : 2 * i + j ≤ e + 1) (hji : j ≤ i) (hseven : e = 7 → i ≤ 3)
    (ha : s / 3 ≤ a) (ha' : a ≤ 2 * s / 5) (hs : 0 ≤ s)
    (hm : (e : ℝ) * m ≤ (i : ℝ) * a + (j : ℝ) * (s - 2 * a)) : m ≤ s / 4 := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (show 0 < e by omega))
  have ha0 : 0 ≤ a := by linarith
  have hsa : 0 ≤ s - 2 * a := by linarith
  rcases eq_or_lt_of_le he with rfl | h8
  · have hi : (i : ℝ) ≤ 3 := by exact_mod_cast hseven rfl
    have hj : (j : ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
    norm_num at hm ⊢
    nlinarith only [hm, mul_le_mul_of_nonneg_right hi ha0, mul_le_mul_of_nonneg_right hj hsa, ha, hs]
  · have h8' : (8 : ℝ) ≤ e := by exact_mod_cast (show 8 ≤ e by omega)
    have hir : (2 : ℝ) * i + j ≤ e + 1 := by exact_mod_cast hle
    have hjr : (3 : ℝ) * j ≤ e + 1 := by exact_mod_cast (show 3 * j ≤ e + 1 by omega)
    have hnonneg : 0 ≤ s - 5 * a / 2 := by linarith
    have hbound : (e : ℝ) * m ≤ (s - a) * (e + 1) / 3 := by
      nlinarith only [hm, mul_le_mul_of_nonneg_right hir (show 0 ≤ a / 2 by positivity),
        mul_le_mul_of_nonneg_right hjr hnonneg]
    have hstep : (s - a) * (e + 1 : ℝ) ≤ (2 * s / 3) * (e + 1 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith only [hbound, hstep,
      mul_le_mul_of_nonneg_right (show (e : ℝ) + 1 ≤ 9 * e / 8 by linarith) hs]

end Erdos361.Row13
