module

public import Erdos361.Exact.OrderFiveTable
public import Erdos361.Exact.ThirdAll
import Erdos361.Exact.FourExact
import Erdos361.Exact.ThirdJoinAll
import Erdos361.Exact.ThirdPlateauProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Both exact counts around one third on every target class -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The third and its reflection have separate endpoint formulas.
Above the third, the plateau applies on multiples of sixty and
the order-four count applies on the other multiples of thirty. -/
noncomputable def thirdCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if s ≤ 1 / 3 then (thirdValue s n, twoThirdsValue (1 - s) n)
  else if 60 ∣ n then (n / 12 + 3, n / 2 - N + n / 12 + 2)
  else if 30 ∣ n then (M / 4 + 2, n / 2 - N + N / 4)
  else orderFiveCounts s n

/-- For each fixed smaller cutoff, one threshold works for both
floor cutoffs and all target classes. -/
theorem third_complete {s : ℝ} (hl : 19 / 60 ≤ s) (hu : s < 13 / 36) :
    ∀ᶠ n : ℕ in atTop,
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdCounts s n := by
  rcases lt_trichotomy s (1 / 3) with hs | rfl | hs
  · have hne : 1 - s ≠ 2 / 3 := by linarith
    filter_upwards [third_interval_counts hl hs.le,
      third_outer_exact (by linarith) hs] with n h60 ho
    simp only [thirdCounts, ite_eq_left hs.le, thirdValue, twoThirdsValue,
      ite_eq_right hs.ne, ite_eq_right hne]
    by_cases hd : 60 ∣ n
    · simp only [ite_eq_left hd, (h60 hd).1, (h60 hd).2]
    · simp only [ite_eq_right hd, (ho hd).1, (ho hd).2]
  · filter_upwards [third_all_exact (by norm_num : (13 : ℝ) / 40 < 1 / 3) le_rfl,
      two_thirds_all_exact (by norm_num : (2 : ℝ) / 3 ≤ 1 - 1 / 3) (by norm_num)]
      with n hlo hhi
    simp only [thirdCounts, ite_eq_left (le_refl _), hlo, hhi]
  obtain ⟨b, hb, -, ho⟩ := order_five_exact
  filter_upwards [third_plateau_counts hs hu, four_real hs (by linarith),
    ho s (by linarith) (by linarith) (Or.inl (by linarith))] with n h60 h4 h5
  simp only [thirdCounts, ite_eq_right hs.not_ge]
  by_cases hd : 60 ∣ n
  · simp only [ite_eq_left hd, (h60 hd).1, (h60 hd).2]
  by_cases h30 : 30 ∣ n
  · obtain ⟨hlo, hhi⟩ := h4 h30 (by omega)
    simp only [ite_eq_right hd, ite_eq_left h30, hlo, hhi]
  · simp only [ite_eq_right hd, ite_eq_right h30, h5 h30]

end Erdos361.Reciprocal
