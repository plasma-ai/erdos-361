module

public import Erdos361.Exact.FinalSevenths
public import Erdos361.Exact.NinthsTable
public import Erdos361.Exact.QuarterBridgeCounts
import Erdos361.Exact.OrderFiveAll
import Erdos361.Exact.SevenRampExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two columns from three sevenths to one half -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Target classes covered without a profile hypothesis. -/
def MiddleCovered (s : ℝ) (n : ℕ) : Prop :=
  ¬ 210 ∣ n ∨ 4620 ∣ n ∨ (s < 4 / 9 ∧ 420 ∣ n) ∨ 11 / 24 ≤ s

/-- Both literal floors. At three sevenths the reflected count on
multiples of 420 loses one compared with the plateau to its right. -/
noncomputable def middleCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if s < 4 / 9 ∧ 210 ∣ n then
    if 4 ∣ n then
      if s = 3 / 7 then (3 * n / 28 + 3, 5 * n / 28 + 2) else finalSwitchCounts s n
    else
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      let e := if s = 3 / 7 then 1 else 0
      (⌊s * n⌋₊ / 4 + 2 + e, n / 2 - N + N / 4 + e)
  else centralCounts s n

private theorem middle_lower {s : ℝ} (hl : 3 / 7 ≤ s) (hu : s < 4 / 9) :
    ∀ᶠ n : ℕ in atTop, (¬ 210 ∣ n ∨ 420 ∣ n) →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = middleCounts s n := by
  have h420 : ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = middleCounts s n := by
    rcases hl.eq_or_lt with rfl | h
    · filter_upwards [final_sevenths_exact] with n he
      intro hd
      have h210 : 210 ∣ n := by omega
      have h4 : 4 ∣ n := by omega
      simpa only [middleCounts, ite_eq_left (And.intro hu h210), ite_eq_left h4, ite_true,
        show (1 : ℝ) - 3 / 7 = 4 / 7 by norm_num] using he hd
    filter_upwards [final_exact_420 h hu] with n he
    intro hd
    rw [middleCounts, ite_eq_left ⟨hu, by omega⟩, ite_eq_left (by omega), ite_eq_right h.ne']
    exact he hd
  have hs : s < 11 / 24 := by linarith
  filter_upwards [order_five_all (by linarith : 0 < s) (by linarith),
    seven_ramp_real (by linarith : 2 / 5 < s) hs, h420] with n ho hr hf
  rintro (hd | hd)
  · rw [middleCounts, ite_eq_right (fun h => hd h.2), centralCounts]
    by_cases h30 : 30 ∣ n
    · have h7 : ¬ 7 ∣ n := by omega
      rw [ite_eq_right (not_not.mpr h30), ite_eq_left ⟨hs, h7⟩]
      exact Prod.ext (hr h30 h7).1 (hr h30 h7).2
    rw [ite_eq_left h30]
    exact ho h30
  exact hf hd

theorem middle_table {s : ℝ} (hl : 3 / 7 ≤ s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, MiddleCovered s n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = middleCounts s n := by
  rcases lt_or_ge s (4 / 9) with h | h
  · filter_upwards [middle_lower hl h] with n he
    rintro (hd | hd | ⟨_, hd⟩ | hd)
    · exact he (Or.inl hd)
    · exact he (Or.inr (by omega))
    · exact he (Or.inr hd)
    · linarith
  rcases lt_or_ge s (11 / 24) with ht | ht
  · filter_upwards [ninths_central h hu] with n he
    rw [middleCounts, ite_eq_right (fun h' => h.not_gt h'.1)]
    rintro (hd | hd | ⟨hs, _⟩ | hs)
    · exact he (Or.inl hd)
    · exact he (Or.inr hd)
    · exact (h.not_gt hs).elim
    · exact (ht.not_ge hs).elim
  filter_upwards [central_closed ht hu] with n he
  intro _
  rwa [middleCounts, ite_eq_right (fun h' => h.not_gt h'.1)]

theorem middle_table_of_profiles {s : ℝ} (hl : 3 / 7 ≤ s) (hu : s ≤ 1 / 2)
    (hq : s < 4 / 9 → QuarterBridgeControl s) (hn : 4 / 9 ≤ s → s < 11 / 24 → NinthsProfile) :
    ∀ᶠ n : ℕ in atTop,
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = middleCounts s n := by
  rcases lt_or_ge s (4 / 9) with h | h
  · filter_upwards [middle_lower hl h, quarter_bridge_counts (by linarith) h (hq h)] with n he hf
    by_cases hd : 210 ∣ n
    · by_cases h4 : 4 ∣ n
      · exact he (Or.inr (by omega))
      rw [middleCounts, ite_eq_left ⟨h, hd⟩, ite_eq_right h4]
      exact Prod.ext (hf hd h4).1 (hf hd h4).2
    exact he (Or.inl hd)
  have hc : ∀ᶠ n : ℕ in atTop,
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = centralCounts s n := by
    rcases lt_or_ge s (11 / 24) with ht | ht
    · exact ninths_central_of_profile (hn h ht) h hu
    exact central_closed ht hu
  filter_upwards [hc] with n he
  rwa [middleCounts, ite_eq_right (fun h' => h.not_gt h'.1)]

end Erdos361.Reciprocal
