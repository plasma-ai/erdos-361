module

public import Erdos361.Exact.FifthsFinite
public import Erdos361.Exact.FifthsFour
public import Erdos361.Exact.OrderFiveAll
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.FifthsLower
import Erdos361.Exact.FifthsProfile
import Erdos361.Exact.FifthsStability
import Erdos361.Exact.FinalTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The endpoint counts and maximizing prefixes at two and three fifths -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- The two prefix lengths differ by one site on this progression. -/
private theorem fifths_control (K : ℕ) :
    ∀ᶠ n in atTop, 30 ∣ n →
      (∀ A ⊆ Icc 1 (2 * n / 5), Avoids A n → n / 10 ≤ A.card →
        FifthsDense n (2 * n / 5) K A) ∧
      (∀ A ⊆ Icc 1 (2 * n / 5 - 1), Avoids A n → n / 10 ≤ A.card →
        FifthsDense n (2 * n / 5 - 1) K A) := by
  have hM : Tendsto (fun n : ℕ => ((2 * n / 5 : ℕ) : ℝ) / n) atTop (𝓝 (2 / 5)) := by
    simpa using final_ratio_limit (i := 2) (j := 5) (by decide)
  have hN : Tendsto (fun n : ℕ => ((2 * n / 5 - 1 : ℕ) : ℝ) / n) atTop (𝓝 (2 / 5)) := by
    have h := hM.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 5] with n hn
    rw [Nat.cast_sub (show 1 ≤ 2 * n / 5 by omega), Nat.cast_one, sub_div]
  filter_upwards [fifths_stable fifths_profile hM K, fifths_stable fifths_profile hN K]
    with n hl hu
  exact fun hd => ⟨hl hd, hu hd⟩

/-- At the lower cutoff the multiples of four can tie the bands.
At the upper cutoff only the band alternative survives. -/
theorem fifths_maximizers (K : ℕ) :
    ∀ᶠ n in atTop, 30 ∣ n →
      (∀ A ⊆ Icc 1 (2 * n / 5), Avoids A n → n / 10 + 2 ≤ A.card →
        K * (Ioc (n / 6) (n / 5) \ A).card ≤ n ∨
          (¬ 4 ∣ n ∧ ∃ x y : ℕ, x % 4 = 1 ∧ y % 4 = 3 ∧
            A = insert x (insert y (multiplesInInterval (2 * n / 5) 4)))) ∧
      (∀ A ⊆ Icc 1 (3 * n / 5), Avoids A n → n / 5 + 1 ≤ A.card →
        K * (Ioc (n / 6) (n / 5) \ A).card ≤ n) := by
  filter_upwards [fifths_control (max K (10 ^ 20)), eventually_ge_atTop (10 ^ 20)] with n h hn
  intro hd
  obtain ⟨hl, hu⟩ := h hd
  constructor
  · intro A hA ha hs
    rcases (fifths_competitive_low hd hn (le_max_right _ _) hA ha hs hl).2 with hb | ⟨h4, hf⟩
    · exact Or.inl ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hb)
    exact Or.inr ⟨h4, fifths_four (by omega) h4 (by omega) (by omega) hA ha hf (by omega)⟩
  · intro A hA ha hs
    have hb := (fifths_competitive_high hd hn (le_max_right _ _) hA ha hs hu).2
    exact (Nat.mul_le_mul (le_max_left _ _)
      (card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left))).trans hb

theorem fifths_exact :
    ∀ᶠ n : ℕ in atTop, 30 ∣ n →
      (maximumSizeReal (2 / 5) n, maximumSizeReal (3 / 5) n) = (n / 10 + 2, n / 5 + 1) := by
  filter_upwards [fifths_control (10 ^ 20), eventually_ge_atTop (10 ^ 20)] with n h hn
  intro hd
  have hlow : ⌊(2 : ℝ) / 5 * n⌋₊ = 2 * n / 5 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (2 * n) 5
  have hhigh : ⌊(3 : ℝ) / 5 * n⌋₊ = 3 * n / 5 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (3 * n) 5
  change (intervalMaximumSize ⌊(2 : ℝ) / 5 * n⌋₊ n, intervalMaximumSize ⌊(3 : ℝ) / 5 * n⌋₊ n) = _
  rw [hlow, hhigh]
  obtain ⟨h₁, h₂⟩ := h hd
  obtain ⟨hl, hu⟩ := fifths_upper hd hn h₁ h₂
  obtain ⟨hl', hu'⟩ := fifths_lower hd (by omega)
  exact Prod.ext (hl.antisymm hl') (hu.antisymm hu')

/-- Both literal floors for all target classes. -/
theorem fifths_all :
    ∀ᶠ n : ℕ in atTop, (maximumSizeReal (2 / 5) n, maximumSizeReal (3 / 5) n) =
      if 30 ∣ n then (n / 10 + 2, n / 5 + 1)
      else (directOffThirty (2 / 5) n, directOffThirty (3 / 5) n) := by
  filter_upwards [fifths_exact, direct_off_thirty (by norm_num : (0 : ℝ) < 2 / 5),
    direct_off_thirty (by norm_num : (0 : ℝ) < 3 / 5)] with n h hl hu
  split
  · exact h ‹_›
  · exact Prod.ext (hl ‹_›) (hu ‹_›)

theorem square_root_fifths :
    SquareRootBound (2 / 5) (fun _ => True) ∧ SquareRootBound (3 / 5) (fun _ => True) := by
  constructor <;> apply square_root_of_thirty (by norm_num) <;>
    apply square_root_of_linear (by norm_num)
  · refine ⟨{1 / 10}, 2, ?_⟩
    filter_upwards [fifths_exact] with n h
    rintro ⟨k, rfl⟩
    refine ⟨1 / 10, by simp, ?_⟩
    rw [(Prod.mk.inj (h (dvd_mul_right 30 k))).1, show 30 * k / 10 = 3 * k by omega]
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨{1 / 5}, 1, ?_⟩
    filter_upwards [fifths_exact] with n h
    rintro ⟨k, rfl⟩
    refine ⟨1 / 5, by simp, ?_⟩
    rw [(Prod.mk.inj (h (dvd_mul_right 30 k))).2, show 30 * k / 5 = 6 * k by omega]
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
