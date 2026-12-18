module

public import Erdos361.Exact.FinalSwitchEleven
import Erdos361.Exact.FinalSwitchBands
import Mathlib.Tactic.Linarith

/-!
# Both lower bounds from three sevenths to four ninths

Use the two different floor cutoffs in the table. At 37/84 the interval
contributes the lower count and the three bands contribute the upper one.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The two columns of the table on multiples of 420. -/
noncomputable def finalSwitchCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let H := ⌊(1 - s) * n⌋₊
  let N := n - H - 1
  let bands := (3 * n / 28 + 3, n / 2 - N + 3 * n / 28 + 2)
  let low := M - n / 3 + 1 + triangularInverse (n - 2 * M)
  if 11 ∣ n then
    if s < 37 / 84 then bands
    else if s = 37 / 84 then (low, n / 6 + 3)
    else (low, n / 6 + 1)
  else if s ≤ 61 / 140 then bands
  else (finalRampCount 11 4 M n + 3, finalRampCount 11 5 H n + 3)

private theorem final_interval_lower {n M : ℕ} (hd : 210 ∣ n) (hn : 0 < n)
    (hl : 3 * n / 7 ≤ M) (hu : M < n / 2) :
    M - n / 3 + 1 + triangularInverse (n - 2 * M) ≤ intervalMaximumSize M n := by
  let L := triangularInverse (n - 2 * M)
  have h := (triangularInverse_spec (n - 2 * M)).1
  change L * (L + 1) / 2 ≤ n - 2 * M at h
  have hL : L < n / 3 := by
    by_contra! hge
    have := Nat.mul_le_mul_left L (show 2 ≤ L + 1 by omega)
    omega
  simpa only [min_eq_left hu.le] using
    half_interval_lower (by omega : 6 ∣ n) (by omega : n / 3 ≤ M) hL h

/-- Every row is attained as a lower bound, uniformly in the real cutoff.
The classification of maximizers is needed only for the reverse inequalities. -/
theorem final_switch_lower {s : ℝ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    {n : ℕ} (hd : 420 ∣ n) (hn : 1000 ≤ n) :
    (finalSwitchCounts s n).1 ≤ maximumSizeReal s n ∧
      (finalSwitchCounts s n).2 ≤ maximumSizeReal (1 - s) n := by
  let M := ⌊s * n⌋₊
  let H := ⌊(1 - s) * n⌋₊
  let N := n - H - 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₁ := mul_lt_mul_of_pos_right hl hn'
  have h₂ := mul_lt_mul_of_pos_right hu hn'
  have hM : 3 * n / 7 ≤ M ∧ M < n / 2 := by
    have hf : (M : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
    have ht : s * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hb : 3 * n < 7 * (M + 1) := by exact_mod_cast
      (show 3 * (n : ℝ) < 7 * ((M : ℝ) + 1) by linarith)
    have hc : 2 * M < n := by exact_mod_cast (show 2 * (M : ℝ) < n by linarith)
    omega
  have hH : n / 2 ≤ H ∧ H < 4 * n / 7 := by
    have hf : (H : ℝ) ≤ (1 - s) * n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
    have ht : (1 - s) * n < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hb : n < 2 * (H + 1) := by exact_mod_cast
      (show (n : ℝ) < 2 * ((H : ℝ) + 1) by linarith)
    have hc : 7 * H < 4 * n := by exact_mod_cast (show 7 * (H : ℝ) < 4 * n by linarith)
    omega
  have hb := final_switch_bands_lower hd (by omega) hM.1
  have ht := final_switch_bands_high_lower (N := N) hd (by omega)
    (by unfold N; omega) (by unfold N; omega)
  rw [show n - N - 1 = H by unfold N; omega] at ht
  change (finalSwitchCounts s n).1 ≤ intervalMaximumSize M n ∧
    (finalSwitchCounts s n).2 ≤ intervalMaximumSize H n
  unfold finalSwitchCounts
  dsimp only
  by_cases h11 : 11 ∣ n
  · rw [ite_eq_left h11]
    by_cases hs : s < 37 / 84
    · rw [ite_eq_left hs]
      exact ⟨hb, ht⟩
    rw [ite_eq_right hs]
    have hi := final_interval_lower (by omega) (by omega) hM.1 hM.2
    by_cases he : s = 37 / 84
    · rw [ite_eq_left he]
      have hv : (47 : ℝ) / 84 * n < (H : ℝ) + 1 := by
        rw [show (47 : ℝ) / 84 = 1 - s by linarith]
        exact Nat.lt_floor_add_one _
      have hh : 47 * n < 84 * (H + 1) := by exact_mod_cast
        (show 47 * (n : ℝ) < 84 * ((H : ℝ) + 1) by linarith)
      exact ⟨hi, (show n / 6 + 3 ≤ n / 2 - N + 3 * n / 28 + 2 by unfold N; omega).trans ht⟩
    rw [ite_eq_right he]
    exact ⟨hi, half_interval_lower_of_ge_half (by omega) (by omega) hH.1⟩
  · rw [ite_eq_right h11]
    by_cases hs : s ≤ 61 / 140
    · rw [ite_eq_left hs]
      exact ⟨hb, ht⟩
    rw [ite_eq_right hs]
    have hlow := final_eleven_lower (M := M) hd h11 hn (by omega)
    have hhigh := final_eleven_lower (M := H) hd h11 hn (by omega)
    rw [ite_eq_right (by omega : ¬ 5 * n ≤ 10 * M)] at hlow
    rw [ite_eq_left (by omega : 5 * n ≤ 10 * H)] at hhigh
    exact ⟨hlow, hhigh⟩

end Erdos361.Reciprocal
