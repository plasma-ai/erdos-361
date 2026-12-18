module

public import Erdos361.Exact.FifthsBridge
public import Erdos361.Exact.FifthsBridgeFloors
public import Erdos361.Exact.FifthsBridgeRamp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # The five rows for targets divisible by 420 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

noncomputable def fifthsBridgeCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let H := ⌊(1 - s) * n⌋₊
  let N := n - H - 1
  let two := (n / 10 + 2, n / 2 - N + n / 10 + 1)
  let three := (M - 9 * n / 28 + 4, 5 * n / 28 + 2)
  if 11 ∣ n then
    if s < 59 / 140 then two else three
  else if s ≤ 21 / 50 then two
  else if s < 71 / 168 then (finalRampCount 11 4 M n + 3, finalRampCount 11 5 H n + 3)
  else three

set_option maxHeartbeats 1000000 in
theorem fifths_bridge_table {s : ℝ} (hl : 2 / 5 < s) (hu : s < 3 / 7) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = fifthsBridgeCounts s n := by
  have hz := tendsto_const_div_atTop_nhds_zero_nat (10 : ℝ)
  have hsep : ∀ᶠ n : ℕ in atTop, s < 59 / 140 → 10 / (n : ℝ) < 59 / 140 - s := by
    by_cases h : s < 59 / 140
    · exact (hz.eventually (gt_mem_nhds (sub_pos.mpr h))).mono fun _ hn _ => hn
    exact Eventually.of_forall fun _ hs => (h hs).elim
  have hramp : ∀ᶠ n : ℕ in atTop, 21 / 50 < s → s < 71 / 168 → 420 ∣ n → ¬ 11 ∣ n →
      maximumSizeReal s n = finalRampCount 11 4 ⌊s * n⌋₊ n + 3 ∧
      maximumSizeReal (1 - s) n = finalRampCount 11 5 ⌊(1 - s) * n⌋₊ n + 3 := by
    by_cases h : 21 / 50 < s ∧ s < 71 / 168
    · exact (fifths_bridge_ramp h.1 h.2).mono fun _ hn _ _ => hn
    exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁, h₂⟩).elim
  filter_upwards [fifths_bridge hl hu, eventually_ge_atTop 10000, hsep, hramp,
    hz.eventually (gt_mem_nhds (sub_pos.mpr hl))] with n hc hn hs hr h
  intro hd
  let M := ⌊s * n⌋₊
  let H := ⌊(1 - s) * n⌋₊
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  rw [div_lt_iff₀ hp] at h
  have hM : (M : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (by linarith) hp.le)
  have hM' : s * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hH : (H : ℝ) ≤ (1 - s) * n := Nat.floor_le (mul_nonneg (by linarith) hp.le)
  have hH' : (1 - s) * n < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht := mul_lt_mul_of_pos_right hu hp
  have hbounds : 4 * n ≤ 10 * M ∧ 5 * n ≤ 10 * H ∧ H < n := by
    exact_mod_cast (show 4 * (n : ℝ) ≤ 10 * M ∧ 5 * (n : ℝ) ≤ 10 * H ∧ (H : ℝ) < n by
      exact ⟨by linarith, by linarith, by linarith⟩)
  obtain ⟨hm, hh, hh'⟩ := hbounds
  obtain ⟨hL, hR⟩ := hc hd
  unfold fifthsBridgeCounts
  dsimp only
  by_cases h11 : 11 ∣ n
  · rw [ite_eq_left h11, hL, hR]
    change (fifthsBridgeLow M n, fifthsBridgeHigh (n - H - 1) n) = _
    unfold fifthsBridgeLow fifthsBridgeHigh
    rw [ite_eq_left h11, ite_eq_left h11]
    by_cases h₀ : s < 59 / 140
    · have hg := (div_lt_iff₀ hp).mp (hs h₀)
      have hle : 140 * M + 280 ≤ 59 * n ∧ 81 * n ≤ 140 * H := by
        exact_mod_cast (show 140 * (M : ℝ) + 280 ≤ 59 * n ∧ 81 * (n : ℝ) ≤ 140 * H by
          constructor <;> linarith)
      rw [ite_eq_left h₀]
      change _ = (n / 10 + 2, n / 2 - (n - H - 1) + n / 10 + 1)
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · have hg := mul_le_mul_of_nonneg_right (le_of_not_gt h₀) hp.le
      have hge : 59 * n < 140 * (M + 1) ∧ 140 * H ≤ 81 * n := by
        exact_mod_cast (show 59 * (n : ℝ) < 140 * (M + 1) ∧ 140 * (H : ℝ) ≤ 81 * n by
          constructor <;> linarith)
      rw [ite_eq_right h₀]
      change _ = (M - 9 * n / 28 + 4, 5 * n / 28 + 2)
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [ite_eq_right h11]
  rcases le_or_gt s (21 / 50) with h₀ | h₀
  · have hg := mul_le_mul_of_nonneg_right h₀ hp.le
    have hl' : 50 * M ≤ 21 * n ∧ 29 * n < 50 * (H + 1) := by
      exact_mod_cast (show 50 * (M : ℝ) ≤ 21 * n ∧ 29 * (n : ℝ) < 50 * (H + 1) by
        constructor <;> linarith)
    obtain ⟨h₁, h₂⟩ := fifths_bridge_left_floors hd h11 hn hm hh hl'.1 hl'.2 hh'
    rw [ite_eq_left h₀]
    exact Prod.ext (hL.trans h₁) (hR.trans h₂)
  rw [ite_eq_right h₀.not_ge]
  rcases lt_or_ge s (71 / 168) with h₁ | h₁
  · rw [ite_eq_left h₁]
    exact Prod.ext (hr h₀ h₁ hd h11).1 (hr h₀ h₁ hd h11).2
  have hg := mul_le_mul_of_nonneg_right h₁ hp.le
  have hu' : 71 * n < 168 * (M + 1) ∧ 168 * H ≤ 97 * n := by
    exact_mod_cast (show 71 * (n : ℝ) < 168 * (M + 1) ∧ 168 * (H : ℝ) ≤ 97 * n by
      constructor <;> linarith)
  obtain ⟨h₂, h₃⟩ := fifths_bridge_right_floors hd h11 hm hh hu'.1 hu'.2
  rw [ite_eq_right h₁.not_gt]
  exact Prod.ext (hL.trans h₂) (hR.trans h₃)

end Erdos361.Reciprocal
