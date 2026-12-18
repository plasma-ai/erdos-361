module

public import Erdos361.Exact.FifthRiseTransfer
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.FifthRiseFinite
import Erdos361.Exact.FifthRiseReflected
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith

/-! # Both counts on the rise to two fifths -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- A competitive reflected set must also have a competitive prefix,
since the complementary pairs above that prefix contribute at most
one site each. -/
theorem fifth_rise_finite {n N : ℕ} (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hl : 3 * n ≤ 8 * N) (hu : 5 * N + 20 ≤ 2 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → N - 3 * n / 10 ≤ A.card →
      10 ^ 20 * (Ioc (n / 6) (n / 5) \ A).card ≤ n) :
    intervalMaximumSize N n = N - 3 * n / 10 + 5 ∧
    intervalMaximumSize (n - N - 1) n = n / 5 + 1 := by
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) (fifth_rise_lower hd hn hl hu)
    intro A hA ha
    by_cases hs : N - 3 * n / 10 ≤ A.card
    · exact fifth_rise_low hd hn hl hu hA ha hs (hc A hA ha hs)
    · omega
  · refine le_antisymm (intervalMaximumSize_le ?_) (fifth_rise_lower_high hd hn hl hu)
    intro A hA ha
    by_contra! h
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    exact h.not_ge (fifth_rise_high hd hn hl hu hA ha (hc _ inter_subset_right hav (by omega)))

/-- Exact counts for any sequence of cutoffs approaching the given ratio. -/
theorem fifth_rise_exact {s : ℝ} (hl : 23 / 60 < s) (hu : s < 2 / 5) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, FifthRiseRange s n →
      intervalMaximumSize (M n) n = M n - 3 * n / 10 + 5 ∧
      intervalMaximumSize (n - M n - 1) n = n / 5 + 1 := by
  filter_upwards [fifth_rise_stable hl hu hM (10 ^ 20), fifth_rise_room hl hu hM,
    eventually_ge_atTop (10 ^ 20)] with n h hr hn
  exact fun hd => fifth_rise_finite hd.1 hn hr.1 hr.2 (h hd)

/-- Use the strict prefix at the reflected cutoff. -/
theorem fifth_rise_real {s : ℝ} (hl : 23 / 60 < s) (hu : s < 2 / 5) :
    ∀ᶠ n : ℕ in atTop, FifthRiseRange s n →
      maximumSizeReal s n = ⌊s * n⌋₊ - 3 * n / 10 + 5 ∧
      maximumSizeReal (1 - s) n = n / 5 + 1 := by
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [N, sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (by linarith : 0 ≤ 1 - s) (by linarith) n
  filter_upwards [fifth_rise_exact hl hu hM, fifth_rise_exact hl hu hN,
    fifth_rise_room hl hu hN] with n hlow hhigh hr
  intro hd
  have hh := (hhigh hd).2
  rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N at *; omega] at hh
  exact ⟨(hlow hd).1, hh⟩

/-- The reflected slope remains one fifth as the prefix slope rises. -/
theorem square_root_fifth_rise {s : ℝ} (hl : 23 / 60 < s) (hu : s < 2 / 5) :
    SquareRootBound s (FifthRiseRange s) ∧ SquareRootBound (1 - s) (FifthRiseRange s) := by
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{s - 3 / 10}, 7, ?_⟩
    filter_upwards [fifth_rise_real hl hu] with n h
    intro hd
    refine ⟨s - 3 / 10, by simp, ?_⟩
    have hle : 3 * n / 10 ≤ ⌊s * n⌋₊ := by
      rw [← Nat.floor_div_eq_div (K := ℝ) (3 * n) 10]
      apply Nat.floor_le_floor
      push_cast
      linarith [mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α := ℝ) n)]
    have h₁ : 10 * ((3 * n / 10 : ℕ) : ℝ) = 3 * n := by
      have := hd.1
      exact_mod_cast (show 10 * (3 * n / 10) = 3 * n by omega)
    obtain ⟨hlo, hhi⟩ := abs_le.mp (Shared.abs_floor_sub_le (show 0 ≤ s by linarith) n)
    rw [(h hd).1, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hle]
    exact abs_le.mpr ⟨by linarith only [hlo, h₁], by linarith only [hhi, h₁]⟩
  · refine ⟨{1 / 5}, 1, ?_⟩
    filter_upwards [fifth_rise_real hl hu] with n h
    intro hd
    refine ⟨1 / 5, by simp, ?_⟩
    have h₁ : 5 * ((n / 5 : ℕ) : ℝ) = n := by
      have := hd.1
      exact_mod_cast (show 5 * (n / 5) = n by omega)
    rw [(h hd).2, Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
