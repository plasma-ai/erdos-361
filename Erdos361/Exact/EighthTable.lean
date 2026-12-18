module

public import Erdos361.Exact.ThirdBridge
public import Erdos361.Exact.EighthPlateauExact
public import Erdos361.Exact.FifthRiseExact
public import Erdos361.Exact.EighthJoinExact
public import Erdos361.Exact.EighthRampExact
public import Erdos361.Exact.EighthRampLeft
public import Erdos361.Exact.EighthRampRight
import all Erdos361.Exact.MiddleCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Both columns between three eighths and two fifths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- On multiples of 420 there is a single switch when eleven divides
the target. Otherwise the order-eleven ramp lies between the two bands. -/
noncomputable def eighthCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  let plateau := (n / 12 + 3, n / 2 - N + n / 12 + 2)
  let rise := (M - 3 * n / 10 + 5, n / 5 + 1)
  if ¬ 420 ∣ n then thirdBridge s n
  else if 11 ∣ n then
    if s < 23 / 60 then plateau
    else if s = 23 / 60 then (n / 12 + 5, n / 5 + 3)
    else rise
  else if s ≤ 91 / 240 then plateau
  else if s < 27 / 70 then
    (finalRampCount 11 3 M n + 3, finalRampCount 11 6 ⌊(1 - s) * n⌋₊ n + 4)
  else rise

private theorem eighth_div {s : ℝ} (hl : 3 / 8 ≤ s) (hu : s < 2 / 5) :
    ∀ᶠ n : ℕ in atTop, 4620 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = eighthCounts s n := by
  rcases lt_trichotomy s (23 / 60) with h | rfl | h
  · filter_upwards [eighth_plateau_counts hl h] with n hc hd
    have h₁ : 420 ∣ n := by omega
    have h₂ : 11 ∣ n := by omega
    simp only [eighthCounts, h₁, h₂, not_true_eq_false, ite_false, ite_true, ite_eq_left h]
    exact Prod.ext (hc h₁ (Or.inr h₂)).1 (hc h₁ (Or.inr h₂)).2
  · filter_upwards [eighth_join_real] with n hc hd
    simp only [eighthCounts, show 420 ∣ n by omega, show 11 ∣ n by omega,
      not_true_eq_false, lt_self_iff_false, ite_false, ite_true,
      show (1 : ℝ) - 23 / 60 = 37 / 60 by norm_num, (hc hd).1, (hc hd).2]
  filter_upwards [fifth_rise_real h hu] with n hc hd
  have hr : FifthRiseRange s n := ⟨by omega, Or.inr (by omega)⟩
  simp only [eighthCounts, show 420 ∣ n by omega, show 11 ∣ n by omega,
    not_true_eq_false, ite_false, ite_true, ite_eq_right h.not_gt, ite_eq_right h.ne',
    (hc hr).1, (hc hr).2]

private theorem eighth_free {s : ℝ} (hl : 3 / 8 ≤ s) (hu : s < 2 / 5) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = eighthCounts s n := by
  rcases lt_trichotomy s (91 / 240) with h | rfl | h
  · filter_upwards [eighth_plateau_counts hl (by linarith)] with n hc hd
    simp only [eighthCounts, hd.1, hd.2, not_true_eq_false, ite_false, ite_eq_left h.le]
    exact Prod.ext (hc hd.1 (Or.inl h)).1 (hc hd.1 (Or.inl h)).2
  · filter_upwards [eighth_ramp_left_counts] with n hc hd
    simp only [eighthCounts, hd.1, hd.2, not_true_eq_false, ite_false,
      ite_eq_left (le_refl _)]
    exact Prod.ext (hc hd).1 (hc hd).2
  rcases lt_trichotomy s (27 / 70) with hs | rfl | hs
  · filter_upwards [eighth_ramp_real h hs] with n hc hd
    simp only [eighthCounts, hd.1, hd.2, not_true_eq_false, ite_false, ite_eq_right h.not_ge,
      ite_eq_left hs, (hc hd).1, (hc hd).2]
  · filter_upwards [eighth_ramp_right_counts] with n hc hd
    have hf : ⌊(27 / 70 : ℝ) * n⌋₊ = 27 * n / 70 := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (27 * n) 70
    have he : 27 * n / 70 - 3 * n / 10 = 3 * n / 35 := by omega
    simp only [eighthCounts, hd.1, hd.2, not_true_eq_false, ite_false, ite_eq_right h.not_ge,
      lt_self_iff_false, (hc hd).1, (hc hd).2, hf, he]
  filter_upwards [fifth_rise_real (by linarith) hu] with n hc hd
  have hr : FifthRiseRange s n := ⟨hd.1, Or.inl hs⟩
  simp only [eighthCounts, hd.1, hd.2, not_true_eq_false, ite_false, ite_eq_right h.not_ge,
    ite_eq_right hs.not_gt, (hc hr).1, (hc hr).2]

theorem eighth_table {s : ℝ} (hl : 3 / 8 ≤ s) (hu : s < 2 / 5) :
    ∀ᶠ n : ℕ in atTop,
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = eighthCounts s n := by
  filter_upwards [third_bridge (by linarith) hu, eighth_div hl hu, eighth_free hl hu]
    with n ho hd hf
  by_cases h : 420 ∣ n
  · by_cases h₁ : 11 ∣ n
    · exact hd (by omega)
    exact hf ⟨h, h₁⟩
  simpa only [eighthCounts, ite_eq_left h] using ho (Or.inl h)

theorem square_root_eighth_table {s : ℝ} (hl : 3 / 8 ≤ s) (hu : s < 2 / 5) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) := by
  refine middle_merge_both (square_root_third_bridge (by linarith) hu)
    (Q := fun n => 420 ∣ n) ?_ (by
      intro n _
      by_cases h : 420 ∣ n
      · exact Or.inr h
      exact Or.inl (Or.inl h))
  refine middle_merge_both (P := fun n => 4620 ∣ n) (Q := fun n => 420 ∣ n ∧ ¬ 11 ∣ n)
    ?_ ?_ (by intro n hn; omega)
  · rcases lt_trichotomy s (23 / 60) with h | rfl | h
    · have hp := square_root_eighth_plateau hl h
      exact middle_merge_both hp hp (fun _ hn => Or.inl ⟨by omega, Or.inr (by omega)⟩)
    · rw [show (1 : ℝ) - 23 / 60 = 37 / 60 by norm_num]
      exact square_root_eighth_join
    have hr := square_root_fifth_rise h hu
    exact middle_merge_both hr hr (fun _ hn => Or.inl ⟨by omega, Or.inr (by omega)⟩)
  rcases lt_trichotomy s (91 / 240) with h | rfl | h
  · have hp := square_root_eighth_plateau hl (by linarith)
    exact middle_merge_both hp hp (fun _ hn => Or.inl ⟨hn.1, Or.inl h⟩)
  · exact square_root_eighth_ramp_left
  rcases lt_trichotomy s (27 / 70) with ht | rfl | ht
  · exact square_root_eighth_ramp h ht
  · exact square_root_eighth_ramp_right
  have hr := square_root_fifth_rise (by linarith) hu
  exact middle_merge_both hr hr (fun _ hn => Or.inl ⟨hn.1, Or.inl ht⟩)

end Erdos361.Reciprocal
