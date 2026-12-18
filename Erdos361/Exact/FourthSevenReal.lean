module

public import Erdos361.Exact.FourthSeven
public import Erdos361.Exact.FourthSevenInterval
public import Erdos361.Exact.OuterReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Real cutoffs on both sides of 37/150

For fixed ratios in the open fourth band the only exception to this
table is the progression of multiples of 420 strictly below 37/150.
Above the transition no divisibility restriction is needed.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem fourth_outer {s : ℝ} (hl : 1 / 5 < s) (hu : s < 1 / 4) :
    ∀ᶠ n in atTop, ¬ 60 ∣ n →
      maximumSizeReal s n = outerValue s n ∧
      maximumSizeReal (1 - s) n = outerValue (1 - s) n := by
  have hs : 0 < s := by linarith
  have hs' : s < 1 := by linarith
  have ht : 0 < 1 - s := by linarith
  have ht' : 1 - s < 1 := by linarith
  filter_upwards [outer_real_exact hs hs', outer_real_exact ht ht',
    eventually_gt_atTop 0] with n hlow hhigh hn
  intro h60
  have hq : leastNondivisor n ≤ 5 := by
    by_contra! h
    have h₃ : 3 ∣ n := dvd_of_lt_leastNondivisor (by decide) (by omega)
    have h₄ : 4 ∣ n := dvd_of_lt_leastNondivisor (by decide) (by omega)
    have h₅ : 5 ∣ n := dvd_of_lt_leastNondivisor (by decide) h
    omega
  have hb : (leastNondivisor n : ℝ) ≤ 5 := by exact_mod_cast hq
  have hprod : ((leastNondivisor n : ℝ) - 1) * s < 1 := by
    linarith [mul_le_mul_of_nonneg_right hb hs.le]
  constructor
  · apply hlow
    rw [outer_modulus_iff hs hs' hn, min_eq_left (by linarith : s ≤ 1 - s)]
    exact hprod
  · apply hhigh
    rw [outer_modulus_iff ht ht' hn, sub_sub_cancel, min_eq_right (by linarith : s ≤ 1 - s)]
    exact hprod

/-- The two real endpoints share a single threshold throughout the
closed interval on multiples of sixty. -/
theorem fourth_interval_real :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n → ∀ s : ℝ, 37 / 150 ≤ s → s ≤ 1 / 4 →
      maximumSizeReal s n = ⌊s * n⌋₊ - n / 5 + 2 + triangularInverse (n - 4 * ⌊s * n⌋₊ + 5) ∧
      maximumSizeReal (1 - s) n = 3 * n / 10 + 1 := by
  filter_upwards [fourth_seven_interval, eventually_gt_atTop 0] with n h hn
  intro hd s hl hu
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : ⌊(1 - s) * n⌋₊ < n := (Nat.floor_lt' hn.ne').mpr
    (by simpa using mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn')
  have hroom (X : ℕ) (hX : X = M ∨ X = N) : 37 * n ≤ 150 * (X + 1) ∧ 4 * X ≤ n := by
    have hb : (X : ℝ) ≤ s * n ∧ s * n ≤ (X : ℝ) + 1 := by
      rcases hX with rfl | rfl
      · exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
      · unfold N
        rw [Nat.cast_sub (by omega : 1 ≤ n - ⌊(1 - s) * n⌋₊), Nat.cast_sub hlt.le, Nat.cast_one]
        constructor
        · linarith [Nat.lt_floor_add_one ((1 - s) * n)]
        · linarith [Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1 - s) hn'.le)]
    constructor
    · exact_mod_cast (show 37 * (n : ℝ) ≤ 150 * (X + 1 : ℝ) by
        linarith [mul_le_mul_of_nonneg_right hl hn'.le])
    · exact_mod_cast (show 4 * (X : ℝ) ≤ n by
        linarith [mul_le_mul_of_nonneg_right hu hn'.le])
  obtain ⟨hl₁, hu₁⟩ := hroom M (Or.inl rfl)
  obtain ⟨hl₂, hu₂⟩ := hroom N (Or.inr rfl)
  have he := (h hd N hl₂ hu₂).2
  rw [show n - N - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega,
    show n / 2 - n / 5 + 1 = 3 * n / 10 + 1 by omega] at he
  exact ⟨(h hd M hl₁ hu₁).1, he⟩

/-- For each fixed cutoff the only excluded targets are multiples of 420
when the smaller ratio is strictly below 37/150. -/
theorem fourth_seven_real {s : ℝ} (hl : 1 / 5 < s) (hu : s < 1 / 4) :
    ∀ᶠ n : ℕ in atTop, (s < 37 / 150 → ¬ 420 ∣ n) →
      let M := ⌊s * n⌋₊
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) =
        if 60 ∣ n then
          if s < 37 / 150 then
            (sevenCount M n + 3, n / 2 - N + sevenCount N n + 1)
          else (M - n / 5 + 2 + triangularInverse (n - 4 * M + 5), 3 * n / 10 + 1)
        else (outerValue s n, outerValue (1 - s) n) := by
  let M (n : ℕ) := ⌊s * n⌋₊
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  by_cases hs : s < 37 / 150
  · have hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s) :=
      Shared.tendsto_div_of_abs_sub_le le_rfl
        (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
    have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
      have h := Shared.tendsto_div_of_abs_sub_le le_rfl
        (Eventually.of_forall (Shared.abs_reflectedCutoff_sub_le
          (show 0 ≤ 1 - s by linarith) (by linarith)))
      rwa [sub_sub_cancel] at h
    filter_upwards [fourth_seven_exact hl hs hM, fourth_seven_exact hl hs hN,
      fourth_outer hl hu, eventually_gt_atTop 0] with n hlow hhigh ho hn
    intro h420
    by_cases hd : 60 ∣ n
    · have h7 : ¬ 7 ∣ n := by have := h420 hs; omega
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hlt : ⌊(1 - s) * n⌋₊ < n := (Nat.floor_lt' hn.ne').mpr
        (by simpa using mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn')
      have he := (hhigh hd h7).2
      rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at he
      simp only [ite_eq_left hd, ite_eq_left hs, Prod.mk.injEq]
      exact ⟨(hlow hd h7).1, he⟩
    · simpa only [ite_eq_right hd, Prod.mk.injEq] using ho hd
  · filter_upwards [fourth_interval_real, fourth_outer hl hu] with n h ho
    intro _
    by_cases hd : 60 ∣ n
    · simpa only [ite_eq_left hd, ite_eq_right hs, Prod.mk.injEq] using
        h hd s (le_of_not_gt hs) hu.le
    · simpa only [ite_eq_right hd, Prod.mk.injEq] using ho hd

end Erdos361.Reciprocal
