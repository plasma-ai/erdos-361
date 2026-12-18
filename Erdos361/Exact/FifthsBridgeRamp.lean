module

public import Erdos361.Exact.FifthsBridgeTransfer
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.FifthsBridgeEleven
import all Erdos361.Exact.FinalSwitchApprox
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Exact counts and the correction inside the first order-eleven ramp -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

theorem fifths_bridge_ramp_control {s : ℝ} (hl : 21 / 50 < s) (hu : s < 71 / 168) :
    FifthsBridgeOn s (fun n => ¬ 11 ∣ n) := by
  intro U S P a m hP hd h11 _ he hm
  obtain ⟨n, hn, h⟩ := (h11.and he).exists
  rw [fifthsBridgeMass, ite_eq_right hn, max_eq_right (max_le (by linarith) (by linarith))] at h
  subst m
  obtain ⟨heq, hfull⟩ := fifths_bridge_interior hP (hd.mono fun _ h => h.1) hl hu hm
  exact ⟨heq, Or.inr (Or.inr ⟨h11, hl.le, hfull⟩)⟩

private theorem fifths_bridge_ramp_wins {s : ℝ} (hl : 21 / 50 < s) (hu : s < 71 / 168) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n → ¬ 11 ∣ n →
      fifthsBridgeLow ⌊s * n⌋₊ n = finalRampCount 11 4 ⌊s * n⌋₊ n + 3 ∧
      fifthsBridgeHigh (n - ⌊(1 - s) * n⌋₊ - 1) n = finalRampCount 11 5 ⌊(1 - s) * n⌋₊ n + 3 := by
  have hz := tendsto_const_div_atTop_nhds_zero_nat (10000 : ℝ)
  filter_upwards [hz.eventually (gt_mem_nhds (show 0 < s - 21 / 50 by linarith)),
    hz.eventually (gt_mem_nhds (show 0 < 71 / 168 - s by linarith)),
    eventually_ge_atTop 10000] with n h h' hn
  intro hd h11
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_lt_iff₀ hp] at h h'
  have bounds (N : ℕ) (h₁ : (N : ℝ) ≤ s * n) (h₂ : s * n ≤ (N : ℝ) + 1) :
      21 * n + 10000 ≤ 50 * N ∧ 168 * N + 10000 ≤ 71 * n := by
    exact_mod_cast (show 21 * (n : ℝ) + 10000 ≤ 50 * N ∧ 168 * (N : ℝ) + 10000 ≤ 71 * n by
      constructor <;> linarith)
  have hM := bounds ⌊s * n⌋₊ (Nat.floor_le (mul_nonneg (by linarith) hp.le)) (Nat.lt_floor_add_one _).le
  let H := ⌊(1 - s) * n⌋₊
  have hH : (H : ℝ) ≤ (1 - s) * n := Nat.floor_le (mul_nonneg (by linarith) hp.le)
  have hH' : (1 - s) * n < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN : 29 * n ≥ 50 * H + 10000 ∧ 97 * n + 10000 ≤ 168 * H := by
    exact_mod_cast (show 29 * (n : ℝ) ≥ 50 * H + 10000 ∧ 97 * (n : ℝ) + 10000 ≤ 168 * H by
      constructor <;> linarith)
  have hb := final_eleven_four_error (M := ⌊s * n⌋₊) hd (by omega)
  have hb' := final_eleven_five_error (M := H) hd (by omega)
  unfold fifthsBridgeLow fifthsBridgeHigh
  rw [ite_eq_right h11, ite_eq_right h11, show n - (n - H - 1) - 1 = H by omega]
  exact ⟨max_eq_right (by omega), max_eq_right (by omega)⟩

theorem fifths_bridge_ramp {s : ℝ} (hl : 21 / 50 < s) (hu : s < 71 / 168) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n → ¬ 11 ∣ n →
      maximumSizeReal s n = finalRampCount 11 4 ⌊s * n⌋₊ n + 3 ∧
      maximumSizeReal (1 - s) n = finalRampCount 11 5 ⌊(1 - s) * n⌋₊ n + 3 := by
  filter_upwards [fifths_bridge_counts_on (by linarith) (by linarith)
    (fifths_bridge_ramp_control hl hu), fifths_bridge_ramp_wins hl hu] with n h h'
  intro hd h11
  exact ⟨(h hd h11).1.trans (h' hd h11).1, (h hd h11).2.trans (h' hd h11).2⟩

private theorem fifths_bridge_ramp_approx {s : ℝ} (hl : 21 / 50 < s) (hu : s < 71 / 168)
    {n : ℕ} (hd : 420 ∣ n) (hn : 1000 ≤ n) :
    |((finalRampCount 11 4 ⌊s * n⌋₊ n + 3 : ℕ) : ℝ) - (5 * s - 1) / 11 * n| ≤ 10 ∧
      |((finalRampCount 11 5 ⌊(1 - s) * n⌋₊ n + 3 : ℕ) : ℝ) -
        (6 * (1 - s) - 3 / 2) / 11 * n| ≤ 10 := by
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  constructor
  · let M := ⌊s * n⌋₊
    let R := finalRampCount 11 4 M n
    have hf : (M : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (by linarith) hp.le)
    have ht : s * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM : 4 * n ≤ 10 * M := by
      have := mul_lt_mul_of_pos_right hl hp
      exact_mod_cast (show 4 * (n : ℝ) ≤ 10 * M by linarith only [this, ht, hn'])
    have h' : 11 * (R : ℝ) + n ≤ 5 * M ∧ 5 * (M : ℝ) ≤ 11 * R + n + 50 := by
      exact_mod_cast final_eleven_four_error hd hM
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [ht, h'.2], by linarith only [hf, h'.1]⟩
  · let M := ⌊(1 - s) * n⌋₊
    let R := finalRampCount 11 5 M n
    have hf : (M : ℝ) ≤ (1 - s) * n := Nat.floor_le (mul_nonneg (by linarith) hp.le)
    have ht : (1 - s) * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM : 5 * n ≤ 10 * M := by
      have := mul_lt_mul_of_pos_right hu hp
      exact_mod_cast (show 5 * (n : ℝ) ≤ 10 * M by linarith only [this, ht, hn'])
    have h' : 22 * (R : ℝ) + 3 * n ≤ 12 * M ∧ 12 * (M : ℝ) ≤ 22 * R + 3 * n + 120 := by
      exact_mod_cast final_eleven_five_error hd hM
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [ht, h'.2], by linarith only [hf, h'.1]⟩

theorem square_root_fifths_bridge_ramp {s : ℝ} (hl : 21 / 50 < s) (hu : s < 71 / 168) :
    SquareRootBound s (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) := by
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{(5 * s - 1) / 11}, 10, ?_⟩
    filter_upwards [fifths_bridge_ramp hl hu, eventually_ge_atTop 1000] with n h hn
    rintro ⟨hd, h11⟩
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    rw [(h hd h11).1]
    exact (fifths_bridge_ramp_approx hl hu hd hn).1
  · refine ⟨{(6 * (1 - s) - 3 / 2) / 11}, 10, ?_⟩
    filter_upwards [fifths_bridge_ramp hl hu, eventually_ge_atTop 1000] with n h hn
    rintro ⟨hd, h11⟩
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    rw [(h hd h11).2]
    exact (fifths_bridge_ramp_approx hl hu hd hn).2

end Erdos361.Reciprocal
