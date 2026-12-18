module

public import Erdos361.Exact.ThirdTable
public import Erdos361.Exact.SevenRightExact
public import Erdos361.Exact.LongThirdExact
public import Erdos361.Exact.ElevenExtendExact
import Erdos361.Exact.FourExact
import Erdos361.Exact.FourCorrection
import Erdos361.Exact.OrderFiveAll
import all Erdos361.Exact.MiddleCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Both columns from the interval below one third to the order-seven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At 13/36 the interval wins on every multiple of sixty.
Above it the target residue decides between the two shapes. -/
noncomputable def thirdBridge (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if s < 13 / 36 then
    if 420 ∣ n ∧ s < 19 / 60 ∧ s ≠ 3 / 10 then
      (M - n / 4 + 2 + triangularInverse (n - 3 * M + 2), n / 4 + 1)
    else thirdTable s n
  else if 60 ∣ n ∧ ¬ 7 ∣ n ∧ 13 / 36 < s then
    (sevenMoreCount M n + 2, n / 2 - N + sevenMoreCount N n + 1)
  else thirdCounts s n

/-- The extra interval below 19/60 reaches further on multiples of 4620. -/
def ThirdBridgeCovered (s : ℝ) (n : ℕ) : Prop :=
  ¬ 420 ∣ n ∨ s = 3 / 10 ∨ (43 / 140 < s ∨ 4620 ∣ n ∧ 11 / 36 < s) ∧ s < 3 / 8

private theorem third_bridge_seven {s : ℝ} (hl : 13 / 36 ≤ s) (hu : s < 2 / 5) :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n → ¬ 7 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdBridge s n := by
  rcases hl.eq_or_lt with rfl | h
  · filter_upwards [seven_right_join] with n h hd h7
    simp only [thirdBridge, lt_self_iff_false, and_false, ite_false, thirdCounts,
      ite_eq_right (by norm_num : ¬ (13 : ℝ) / 36 ≤ 1 / 3), ite_eq_left hd,
      show (1 : ℝ) - 13 / 36 = 23 / 36 by norm_num, (h hd h7).1, (h hd h7).2]
  filter_upwards [seven_right_real h hu] with n h7 hd hn
  simp only [thirdBridge, ite_eq_right hl.not_gt, ite_eq_left (And.intro hd (And.intro hn h))]
  exact Prod.ext (h7 hd hn).1 (h7 hd hn).2

private theorem third_bridge_long {s : ℝ} (hl : 13 / 36 ≤ s) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n → s < 3 / 8 →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdBridge s n := by
  by_cases hu : s < 3 / 8
  · filter_upwards [long_third_counts (by linarith) hu] with n h hd _
    have h60 : 60 ∣ n := by omega
    have h7 : 7 ∣ n := by omega
    simp only [thirdBridge, ite_eq_right hl.not_gt, h7, not_true_eq_false, false_and,
      and_false, ite_false, thirdCounts, ite_eq_right (by linarith : ¬ s ≤ 1 / 3),
      ite_eq_left h60, (h hd).1, (h hd).2]
  exact Eventually.of_forall fun _ _ h => (hu h).elim

theorem third_bridge {s : ℝ} (hl : 8 / 27 ≤ s) (hu : s < 2 / 5) :
    ∀ᶠ n : ℕ in atTop, ThirdBridgeCovered s n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdBridge s n := by
  rcases lt_or_ge s (13 / 36) with h | h
  · by_cases hprev : 19 / 60 ≤ s ∨ s = 3 / 10
    · filter_upwards [third_table hl h] with n he _
      have hn : ¬ (420 ∣ n ∧ s < 19 / 60 ∧ s ≠ 3 / 10) := by
        rintro ⟨_, ht, hne⟩
        exact hne (hprev.resolve_left ht.not_ge)
      simpa only [thirdBridge, ite_eq_left h, ite_eq_right hn] using
        he (hprev.imp_right Or.inr)
    push Not at hprev
    have hr : ∀ᶠ n : ℕ in atTop, 420 ∣ n → ThirdBridgeCovered s n →
        maximumSizeReal s n =
          ⌊s * n⌋₊ - n / 4 + 2 + triangularInverse (n - 3 * ⌊s * n⌋₊ + 2) ∧
        maximumSizeReal (1 - s) n = n / 4 + 1 := by
      by_cases ho : 43 / 140 < s
      · filter_upwards [eleven_extend_real ho (by linarith [hprev.1])] with n he hd _
        exact he hd
      by_cases ht : 11 / 36 < s
      · filter_upwards [thirteen_extend_real ht (by linarith [hprev.1])] with n he hd hn
        exact he ((((hn.resolve_left (not_not.mpr hd)).resolve_left hprev.2).1.resolve_left ho).1)
      exact Eventually.of_forall fun _ hd hn =>
        (ht ((((hn.resolve_left (not_not.mpr hd)).resolve_left hprev.2).1.resolve_left ho).2)).elim
    filter_upwards [third_table hl h, hr] with n he hi hn
    by_cases hd : 420 ∣ n
    · simp only [thirdBridge, ite_eq_left h, ite_eq_left (And.intro hd hprev),
        (hi hd hn).1, (hi hd hn).2]
    simpa only [thirdBridge, ite_eq_left h, hd, false_and, ite_false] using
      he (Or.inr (Or.inl hd))
  filter_upwards [third_bridge_seven h hu, third_bridge_long h,
    four_real (by linarith) hu, order_five_all (by linarith : 0 < s) (by linarith)]
    with n h7 h420 h4 h5 hn
  by_cases hd : 60 ∣ n
  · by_cases hdiv : 7 ∣ n
    · have ht : 420 ∣ n := by omega
      exact h420 ht (((hn.resolve_left (not_not.mpr ht)).resolve_left (by linarith)).2)
    exact h7 hd hdiv
  simp only [thirdBridge, ite_eq_right h.not_gt, hd, false_and, ite_false, thirdCounts,
    ite_eq_right (by linarith : ¬ s ≤ 1 / 3)]
  by_cases h30 : 30 ∣ n
  · rw [ite_eq_left h30]
    exact Prod.ext (h4 h30 (by omega)).1 (h4 h30 (by omega)).2
  rw [ite_eq_right h30]
  exact h5 h30

theorem square_root_third_bridge {s : ℝ} (hl : 8 / 27 ≤ s) (hu : s < 2 / 5) :
    SquareRootBound s (ThirdBridgeCovered s) ∧
      SquareRootBound (1 - s) (ThirdBridgeCovered s) := by
  rcases lt_or_ge s (13 / 36) with h | h
  · have hp := square_root_third_table hl h
    rcases le_or_gt (19 / 60) s with hs | hs
    · rw [show ThirdBridgeCovered s = ThirdCovered s by
        funext n
        simp [ThirdBridgeCovered, ThirdCovered, hs, show 43 / 140 < s by linarith,
          show s < 3 / 8 by linarith]]
      exact hp
    by_cases ho : 43 / 140 < s
    · exact middle_merge_both hp (square_root_eleven_extend ho (by linarith))
        (by intro n _; unfold ThirdCovered; omega)
    by_cases ht : 11 / 36 < s
    · refine middle_merge_both hp (square_root_thirteen_extend ht (by linarith)) ?_
      intro n hn
      rcases hn with hn | hn | ⟨hn, _⟩
      · exact Or.inl (Or.inr (Or.inl hn))
      · exact Or.inl (Or.inr (Or.inr hn))
      · exact Or.inr (hn.resolve_left ho).1
    rw [show ThirdBridgeCovered s = ThirdCovered s by
      funext n
      simp [ThirdBridgeCovered, ThirdCovered, hs.not_ge, ho, ht]]
    exact hp
  have hp : SquareRootBound s (fun n => ¬ 420 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => ¬ 420 ∣ n) := by
    refine middle_merge_both (square_root_order_five (by linarith) (by linarith))
      (Q := fun n => 30 ∣ n ∧ ¬ 420 ∣ n) ?_ (by intro n hn; omega)
    exact middle_merge_both (square_root_four (by linarith) hu)
      (square_root_seven_right h hu) (by intro n hn; omega)
  by_cases ht : s < 3 / 8
  · exact middle_merge_both hp (square_root_long_third (by linarith) ht) (by intro n _; omega)
  rw [show ThirdBridgeCovered s = fun n => ¬ 420 ∣ n by
    funext n
    simp [ThirdBridgeCovered, ht, show s ≠ 3 / 10 by linarith]]
  exact hp

end Erdos361.Reciprocal
