module

public import Erdos361.Exact.ThirdSides
public import Erdos361.Exact.TwoBandRight
public import Erdos361.Exact.TenRiseExact
public import Erdos361.Exact.TenSideReal
import all Erdos361.Exact.MiddleCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The complete third table and its extension to two sevenths -/

@[expose] public section

open Filter
open scoped Classical

namespace Erdos361.Reciprocal

/-- Three rows fill the gap below one third on multiples of 420.
Divisibility by eleven determines where the two-band count ends. -/
noncomputable def thirdRangeCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if ThirdSideCovered s n then thirdSideCounts s n
  else if s ≤ 921 / 3080 then
    (if s = 921 / 3080 then 3 * n / 56 + 7 else (3 * n + 55) / 56 + 4,
      n / 2 - (n - ⌊(1 - s) * n⌋₊ - 1) + (3 * n + 55) / 56 + 1)
  else if s < 3 / 10 then (⌊s * n⌋₊ - 27 * n / 110 + 7, 14 * n / 55 + 1)
  else (tenSideRealLow s n, tenSideRealHigh s n)

private theorem third_range_late {s : ℝ} (hu : s < 3 / 8) :
    ∀ᶠ n in atTop, (8 / 27 ≤ s ∨ 420 ∣ n) → ThirdSideCovered s n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdRangeCounts s n := by
  by_cases h : 8 / 27 ≤ s
  · filter_upwards [third_sides h hu] with n hc _ hn
    simpa only [thirdRangeCounts, ite_eq_left hn] using hc hn
  filter_upwards with n hd hn
  rcases hn with hn | hn | hn | hn
  · exact (hn (hd.resolve_left h)).elim
  · linarith
  · linarith [hn.1]
  · linarith

private theorem third_range_early {s : ℝ} (hl : 2 / 7 < s) (hu : s ≤ 921 / 3080) :
    ∀ᶠ n in atTop, ¬ ThirdSideCovered s n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdRangeCounts s n := by
  have hfree : ∀ᶠ n in atTop, 420 ∣ n → ¬ 11 ∣ n → s ≤ 83 / 280 →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdRangeCounts s n := by
    by_cases hs : s ≤ 83 / 280
    · filter_upwards [two_band_right_real hl hs] with n hc hd h11 _
      have ht : TwoBandRightClass (83 / 280) n := ⟨hd, Or.inl ⟨rfl, h11⟩⟩
      have hn : ¬ ThirdSideCovered s n := by
        simp [ThirdSideCovered, hd, hs.not_gt, show s ≠ 3 / 10 by linarith,
          show ¬ 11 / 36 ≤ s by linarith]
      simp only [thirdRangeCounts, ite_eq_right hn, ite_eq_left hu, (hc ht).1, (hc ht).2]
    exact Eventually.of_forall fun _ _ _ h => (hs h).elim
  filter_upwards [two_band_right_real hl hu, hfree] with n hc hf hn
  have hd : 420 ∣ n := by by_contra h; exact hn (Or.inl h)
  by_cases h11 : 11 ∣ n
  · have ht : TwoBandRightClass (921 / 3080) n := ⟨hd, Or.inr ⟨rfl, h11⟩⟩
    simp only [thirdRangeCounts, ite_eq_right hn, ite_eq_left hu, (hc ht).1, (hc ht).2]
  exact hf hd h11 (le_of_not_gt fun h => hn (Or.inr (Or.inr (Or.inl ⟨h, h11⟩))))

private theorem third_range_exception {s : ℝ} {n : ℕ} (hs : 921 / 3080 < s)
    (hn : ¬ ThirdSideCovered s n) : 4620 ∣ n ∧ s ≠ 3 / 10 ∧ s < 11 / 36 := by
  have hd : 420 ∣ n := by by_contra h; exact hn (Or.inl h)
  have h11 : 11 ∣ n := by
    by_contra h
    exact hn (Or.inr (Or.inr (Or.inl ⟨by linarith, h⟩)))
  exact ⟨by omega, fun h => hn (Or.inr (Or.inl h)),
    lt_of_not_ge fun h => hn (Or.inr (Or.inr (Or.inr h)))⟩

theorem third_range {s : ℝ} (hl : 2 / 7 < s) (hu : s < 3 / 8) :
    ∀ᶠ n in atTop, (8 / 27 ≤ s ∨ 420 ∣ n) →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdRangeCounts s n := by
  have he : ∀ᶠ n in atTop, ¬ ThirdSideCovered s n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdRangeCounts s n := by
    rcases le_or_gt s (921 / 3080) with h | h
    · exact third_range_early hl h
    rcases lt_or_ge s (3 / 10) with hs | hs
    · filter_upwards [ten_rise_real h hs] with n hc hn
      have hd := (third_range_exception h hn).1
      simp only [thirdRangeCounts, ite_eq_right hn, ite_eq_right h.not_ge, ite_eq_left hs,
        (hc hd).1, (hc hd).2]
    by_cases ht : 3 / 10 < s ∧ s < 11 / 36
    · filter_upwards [ten_side_real ht.1 ht.2] with n hc hn
      have hd := (third_range_exception h hn).1
      simp only [thirdRangeCounts, ite_eq_right hn, ite_eq_right h.not_ge,
        ite_eq_right hs.not_gt, (hc hd).1, (hc hd).2]
    refine Eventually.of_forall fun n hn => ?_
    obtain ⟨_, hne, hu⟩ := third_range_exception h hn
    exact (ht ⟨hs.lt_of_ne hne.symm, hu⟩).elim
  filter_upwards [third_range_late hu, he] with n hc he hd
  exact (em (ThirdSideCovered s n)).elim (hc hd) he

theorem square_root_third_range {s : ℝ} (hl : 2 / 7 < s) (hu : s < 3 / 8) :
    SquareRootBound s (fun n => 8 / 27 ≤ s ∨ 420 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 8 / 27 ≤ s ∨ 420 ∣ n) := by
  by_cases hs : 83 / 280 < s
  · have hp := square_root_third_sides (by linarith : 8 / 27 ≤ s) hu
    rcases le_or_gt s (921 / 3080) with h | h
    · refine middle_merge_both hp (square_root_two_band_right hl h) ?_
      intro n _
      by_cases hd : 420 ∣ n
      · by_cases h11 : 11 ∣ n
        · exact Or.inr ⟨hd, Or.inr ⟨rfl, h11⟩⟩
        exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hs, h11⟩)))
      exact Or.inl (Or.inl hd)
    by_cases ht : s = 3 / 10 ∨ 11 / 36 ≤ s
    · exact middle_merge_both hp hp (fun _ _ =>
        Or.inl (Or.inr (ht.imp_right Or.inr)))
    push Not at ht
    have hd : SquareRootBound s (fun n => 4620 ∣ n) ∧
        SquareRootBound (1 - s) (fun n => 4620 ∣ n) := by
      rcases lt_or_gt_of_ne ht.1 with ht' | ht'
      · exact square_root_ten_rise h ht'
      exact square_root_ten_side ht' ht.2
    exact middle_merge_both hp hd (fun n _ =>
      (em (ThirdSideCovered s n)).imp_right fun hn => (third_range_exception h hn).1)
  have he := middle_merge_both (R := fun n => 420 ∣ n)
    (square_root_two_band_right hl (le_of_not_gt hs))
    (square_root_two_band_right hl (by linarith : s ≤ 921 / 3080)) (by
      intro n hn
      by_cases h11 : 11 ∣ n
      · exact Or.inr ⟨hn, Or.inr ⟨rfl, h11⟩⟩
      exact Or.inl ⟨hn, Or.inl ⟨rfl, h11⟩⟩)
  by_cases h : 8 / 27 ≤ s
  · refine middle_merge_both (square_root_third_sides h hu) he ?_
    intro n _
    by_cases hd : 420 ∣ n
    · exact Or.inr hd
    exact Or.inl (Or.inl hd)
  simpa only [h, false_or] using he

end Erdos361.Reciprocal
