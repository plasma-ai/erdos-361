module

public import Erdos361.Exact.ThirdBridge
public import Erdos361.Exact.ElevenSideExact
public import Erdos361.Exact.ThirteenJoinExact
import all Erdos361.Exact.MiddleCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two order-eleven rows and the joins below one third -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At the join with order thirteen the reflected count has two exceptional residues. -/
noncomputable def thirdSideCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let H := ⌊(1 - s) * n⌋₊
  if 420 ∣ n ∧ ¬ 11 ∣ n ∧ s < 43 / 140 ∧ s ≠ 3 / 10 then
    if s < 3 / 10 then (finalRampCount 11 2 M n + 4, finalRampCount 11 7 H n + 4)
    else (finalRampCount 11 3 M n + 3, finalRampCount 11 6 H n + 4)
  else if 4620 ∣ n ∧ s = 11 / 36 then
    (M - n / 4 + 2 + triangularInverse (n - 3 * M + 2),
      n / 4 + 1 + if n / 4620 % 39 = 31 ∨ n / 4620 % 39 = 34 then 1 else 0)
  else thirdBridge s n

def ThirdSideCovered (s : ℝ) (n : ℕ) : Prop :=
  ¬ 420 ∣ n ∨ s = 3 / 10 ∨ (83 / 280 < s ∧ ¬ 11 ∣ n) ∨ 11 / 36 ≤ s

private theorem third_side_free {s : ℝ} (hl : 8 / 27 ≤ s) (hu : s < 3 / 8) :
    ∀ᶠ n : ℕ in atTop, ¬ 420 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdSideCounts s n := by
  filter_upwards [third_bridge hl (by linarith)] with n h hd
  simp only [thirdSideCounts, hd, show ¬ 4620 ∣ n by omega, false_and, ite_false]
  exact h (Or.inl hd)

private theorem third_side_join :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      (maximumSizeReal (43 / 140) n, maximumSizeReal (1 - 43 / 140) n) =
        thirdSideCounts (43 / 140) n := by
  filter_upwards [eleven_side_join_real] with n h hd
  simp only [thirdSideCounts, lt_self_iff_false, false_and, and_false, ite_false,
    show (43 : ℝ) / 140 ≠ 11 / 36 by norm_num,
    thirdBridge, ite_eq_left (by norm_num : (43 : ℝ) / 140 < 13 / 36),
    ite_eq_left (show 420 ∣ n ∧ (43 : ℝ) / 140 < 19 / 60 ∧ (43 : ℝ) / 140 ≠ 3 / 10 from
      ⟨hd, by norm_num, by norm_num⟩), (h hd).1, (h hd).2]

private theorem third_side_div {s : ℝ} (hl : 11 / 36 ≤ s) (hu : s < 3 / 8) :
    ∀ᶠ n : ℕ in atTop, 4620 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdSideCounts s n := by
  rcases hl.eq_or_lt with rfl | h
  · filter_upwards [thirteen_join_real] with n hc hd
    simp only [thirdSideCounts, show 11 ∣ n by omega, hd, not_true_eq_false, false_and,
      and_false, and_self, ite_true, ite_false, (hc hd).1, (hc hd).2]
  filter_upwards [third_bridge (by linarith : 8 / 27 ≤ s) (by linarith)] with n hc hd
  simp only [thirdSideCounts, show 11 ∣ n by omega, not_true_eq_false, false_and,
    and_false, h.ne', ite_false]
  exact hc (Or.inr (Or.inr ⟨Or.inr ⟨hd, h⟩, hu⟩))

theorem third_sides {s : ℝ} (hl : 8 / 27 ≤ s) (hu : s < 3 / 8) :
    ∀ᶠ n : ℕ in atTop, ThirdSideCovered s n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdSideCounts s n := by
  by_cases h : s = 3 / 10 ∨ 43 / 140 < s
  · filter_upwards [third_bridge hl (by linarith)] with n hc _
    have he : ¬ (s < 43 / 140 ∧ s ≠ 3 / 10) := by rcases h with h | h <;> grind
    have hn : s ≠ 11 / 36 := by rcases h with h | h <;> linarith
    simp only [thirdSideCounts, he, hn, and_false, ite_false]
    exact hc (Or.inr (h.imp_right fun h => ⟨Or.inl h, hu⟩))
  push Not at h
  rcases h.2.eq_or_lt with he | ht
  · subst s
    filter_upwards [third_side_free hl hu, third_side_join] with n ho hj _
    exact (em (420 ∣ n)).elim hj ho
  have hd : ∀ᶠ n : ℕ in atTop, 4620 ∣ n → 11 / 36 ≤ s →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdSideCounts s n := by
    by_cases hs : 11 / 36 ≤ s
    · filter_upwards [third_side_div hs hu] with n hc hn _
      exact hc hn
    exact Eventually.of_forall fun _ _ h => (hs h).elim
  by_cases hs : 83 / 280 < s
  · have hr : ∀ᶠ n : ℕ in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
        (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdSideCounts s n := by
      rcases lt_or_gt_of_ne h.1 with ht' | ht'
      · filter_upwards [eleven_side_left_real hs ht'] with n hc hn
        simp only [thirdSideCounts, ite_eq_left (show 420 ∣ n ∧ ¬ 11 ∣ n ∧ s < 43 / 140 ∧
          s ≠ 3 / 10 from ⟨hn.1, hn.2, ht, h.1⟩), ite_eq_left ht', (hc hn).1, (hc hn).2]
      filter_upwards [eleven_side_right_real ht' ht] with n hc hn
      simp only [thirdSideCounts, ite_eq_left (show 420 ∣ n ∧ ¬ 11 ∣ n ∧ s < 43 / 140 ∧
        s ≠ 3 / 10 from ⟨hn.1, hn.2, ht, h.1⟩), ite_eq_right ht'.not_gt,
        (hc hn).1, (hc hn).2]
    filter_upwards [third_side_free hl hu, hd, hr] with n ho hd hr hn
    by_cases h420 : 420 ∣ n
    · by_cases h11 : 11 ∣ n
      · exact hd (by omega) (by simp [ThirdSideCovered, h420, h11, h.1] at hn; exact hn)
      exact hr ⟨h420, h11⟩
    exact ho h420
  filter_upwards [third_side_free hl hu] with n ho hn
  exact ho (by simpa [ThirdSideCovered, hs, h.1, show ¬ 11 / 36 ≤ s by linarith] using hn)

theorem square_root_third_sides {s : ℝ} (hl : 8 / 27 ≤ s) (hu : s < 3 / 8) :
    SquareRootBound s (ThirdSideCovered s) ∧ SquareRootBound (1 - s) (ThirdSideCovered s) := by
  have hp := square_root_third_bridge hl (by linarith)
  by_cases h : s = 3 / 10 ∨ 43 / 140 < s
  · have ht : ∀ n, ThirdBridgeCovered s n :=
      fun _ => Or.inr (h.imp_right fun h => ⟨Or.inl h, hu⟩)
    exact middle_merge_both hp hp (fun n _ => Or.inl (ht n))
  push Not at h
  rcases h.2.eq_or_lt with he | ht
  · subst s
    exact middle_merge_both hp square_root_eleven_side_join (by
      intro n _
      by_cases hd : 420 ∣ n
      · exact Or.inr hd
      exact Or.inl (Or.inl hd))
  have hd : SquareRootBound s (fun n => ThirdBridgeCovered s n ∨ 11 / 36 ≤ s ∧ 4620 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => ThirdBridgeCovered s n ∨ 11 / 36 ≤ s ∧ 4620 ∣ n) := by
    by_cases he : s = 11 / 36
    · subst s
      exact middle_merge_both hp square_root_thirteen_join (fun _ h => h.imp_right And.right)
    refine middle_merge_both hp hp ?_
    rintro n (hn | ⟨hs, hn⟩)
    · exact Or.inl hn
    exact Or.inl (Or.inr (Or.inr ⟨Or.inr ⟨hn, lt_of_le_of_ne hs (Ne.symm he)⟩, hu⟩))
  by_cases hs : 83 / 280 < s
  · have hr : SquareRootBound s (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) ∧
        SquareRootBound (1 - s) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) := by
      rcases lt_or_gt_of_ne h.1 with h' | h'
      · exact square_root_eleven_side_left hs h'
      exact square_root_eleven_side_right h' ht
    refine middle_merge_both hd hr ?_
    intro n hn
    by_cases h420 : 420 ∣ n
    · by_cases h11 : 11 ∣ n
      · have ht : 11 / 36 ≤ s := by simpa [ThirdSideCovered, h420, h11, h.1] using hn
        exact Or.inl (Or.inr ⟨ht, by omega⟩)
      exact Or.inr ⟨h420, h11⟩
    exact Or.inl (Or.inl (Or.inl h420))
  refine middle_merge_both hp hp ?_
  intro n hn
  exact Or.inl (Or.inl (by
    simpa [ThirdSideCovered, hs, h.1, show ¬ 11 / 36 ≤ s by linarith] using hn))

end Erdos361.Reciprocal
