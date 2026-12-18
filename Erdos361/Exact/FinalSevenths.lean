module

public import Erdos361.Exact.FinalTable
import Erdos361.Exact.FinalTransfer
import Erdos361.Exact.FinalBandShape
import Erdos361.Exact.FinalBandRank
import Erdos361.Exact.FinalSwitchBands
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact counts at three sevenths and four sevenths on multiples of 420

The plateau extends past three sevenths for both divisibility classes.
An avoiding prefix of the required size is still competitive at an
interior point of that plateau. In the reflected column we must also
account for the last site, whose complement is exactly three sevenths.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- Any competitive prefix through three sevenths has a dense first band. -/
theorem final_sevenths_stability (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n → ∀ A ⊆ Icc 1 (3 * n / 7), Avoids A n →
      3 * n / 28 ≤ A.card → K * (Ioc (n / 8) (n / 7) \ A).card ≤ n := by
  have hN : Tendsto (fun n : ℕ => ((13 * n / 30 : ℕ) : ℝ) / n) atTop (𝓝 (13 / 30)) := by
    simpa using final_ratio_limit (i := 13) (j := 30) (by decide)
  filter_upwards [final_stability_420 (by norm_num) (by norm_num) hN K] with n h
  intro hd A hA ha hs
  have hsub := hA.trans (Icc_subset_Icc le_rfl (show 3 * n / 7 ≤ 13 * n / 30 by omega))
  have hcomp : FinalCompetitive (13 / 30) n A := by
    have hm : finalMass (13 / 30) n = 3 / 28 := by
      unfold finalMass
      split <;> apply max_eq_left <;> norm_num
    have hcard : 3 * (n : ℝ) ≤ 28 * A.card := by
      exact_mod_cast (show 3 * n ≤ 28 * A.card by omega)
    rw [FinalCompetitive, hm]
    linarith
  have hh := h hd A hsub ha hcomp
  norm_num [FinalDense] at hh
  exact hh

/-- Both literal cutoffs force the same density condition on a set
attaining the lower bound. -/
theorem final_sevenths_control (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      (∀ A ⊆ Icc 1 (3 * n / 7), Avoids A n → 3 * n / 28 + 3 ≤ A.card →
        K * (Ioc (n / 8) (n / 7) \ A).card ≤ n) ∧
      (∀ A ⊆ Icc 1 (4 * n / 7), Avoids A n → 5 * n / 28 + 2 ≤ A.card →
        K * (Ioc (n / 8) (n / 7) \ (A ∩ Icc 1 (3 * n / 7 - 1))).card ≤ n) := by
  filter_upwards [final_sevenths_stability K, eventually_ge_atTop 420] with n h hn
  intro hd
  refine ⟨fun A hA ha hs => h hd A hA ha (by omega), ?_⟩
  intro A hA ha hs
  let N := 3 * n / 7 - 1
  have hA' : A ⊆ Icc 1 (n - N - 1) := by
    rwa [show n - N - 1 = 4 * n / 7 by unfold N; omega]
  have hp := outer_pairs (N := N) (by unfold N; omega) hA' ha
  apply h hd (A ∩ Icc 1 N) (inter_subset_right.trans (Icc_subset_Icc le_rfl (Nat.sub_le _ _)))
  · exact fun B hb => ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
  · unfold N at *
    omega

/-- The extra site in the upper column either is absent or forces
the prefix to avoid three sevenths of the target as well. -/
theorem final_sevenths_exact :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      (maximumSizeReal (3 / 7) n, maximumSizeReal (4 / 7) n) =
        (3 * n / 28 + 3, 5 * n / 28 + 2) := by
  filter_upwards [final_sevenths_control (10 ^ 20), eventually_ge_atTop (10 ^ 20)] with n h hn
  intro hd
  have hlow : ⌊(3 : ℝ) / 7 * n⌋₊ = 3 * n / 7 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (3 * n) 7
  have hhigh : ⌊(4 : ℝ) / 7 * n⌋₊ = 4 * n / 7 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (4 * n) 7
  change (intervalMaximumSize ⌊(3 : ℝ) / 7 * n⌋₊ n, intervalMaximumSize ⌊(4 : ℝ) / 7 * n⌋₊ n) = _
  rw [hlow, hhigh]
  obtain ⟨h₁, h₂⟩ := h hd
  have hD : 1200 ≤ n / 100000 := by omega
  apply Prod.ext
  · change intervalMaximumSize (3 * n / 7) n = 3 * n / 28 + 3
    refine le_antisymm (intervalMaximumSize_le ?_) (final_switch_bands_lower hd (by omega) le_rfl)
    intro A hA ha
    rcases le_total A.card (3 * n / 28 + 3) with h | h
    · exact h
    have := h₁ A hA ha h
    have hc := final_band_local hd hA (by omega) ha hD (by omega)
    exact final_band_rank_upper (D := n / 100000) hd (by omega) (by omega) ha hc
  · change intervalMaximumSize (4 * n / 7) n = 5 * n / 28 + 2
    refine le_antisymm (intervalMaximumSize_le ?_) ?_
    · intro A hA ha
      rcases le_total A.card (5 * n / 28 + 2) with h | h
      · exact h
      have hholes := h₂ A hA ha h
      have hc (N : ℕ) (hlo : 3 * n / 7 - 1 ≤ N) (hhi : N ≤ 3 * n / 7) :=
        final_band_local hd (N := N) (A := A ∩ Icc 1 N) inter_subset_right (by omega)
          (fun B hb => ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left)))
          hD (by
            have hsub : A ∩ Icc 1 (3 * n / 7 - 1) ⊆ A ∩ Icc 1 N :=
              subset_inter inter_subset_left (inter_subset_right.trans (Icc_subset_Icc le_rfl hlo))
            have hle := card_le_card (sdiff_subset_sdiff (Subset.refl (Ioc (n / 8) (n / 7))) hsub)
            omega)
      by_cases h4 : 4 * n / 7 ∈ A
      · have := final_band_rank_end hd (D := n / 100000) (by omega) (by omega) ha h4 hA
          (hc _ le_rfl (Nat.sub_le _ _))
        omega
      have hsub : A ⊆ Icc 1 (n - 3 * n / 7 - 1) := by
        intro x hx
        have := mem_Icc.mp (hA hx)
        have : x ≠ 4 * n / 7 := fun he => h4 (he ▸ hx)
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      have := final_band_rank_upper_high (N := 3 * n / 7) (D := n / 100000) hd
        (by omega) (by omega) ha (by omega) hsub (hc _ (Nat.sub_le _ _) le_rfl)
      omega
    · have h := final_switch_bands_high_lower hd (by omega) le_rfl (by omega)
      rw [show n / 2 - 3 * n / 7 + 3 * n / 28 + 2 = 5 * n / 28 + 2 by omega] at h
      exact h.trans (intervalMaximumSize_le fun A hA ha =>
        le_intervalMaximumSize (hA.trans (Icc_subset_Icc le_rfl (by omega))) ha)

theorem square_root_final_sevenths :
    SquareRootBound (3 / 7) (fun n => 420 ∣ n) ∧ SquareRootBound (4 / 7) (fun n => 420 ∣ n) := by
  constructor <;> apply square_root_of_linear (by norm_num)
  · refine ⟨{3 / 28}, 3, ?_⟩
    filter_upwards [final_sevenths_exact] with n h
    rintro ⟨k, rfl⟩
    refine ⟨3 / 28, by simp, ?_⟩
    rw [(Prod.mk.inj (h (dvd_mul_right 420 k))).1, show 3 * (420 * k) / 28 = 45 * k by omega]
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨{5 / 28}, 2, ?_⟩
    filter_upwards [final_sevenths_exact] with n h
    rintro ⟨k, rfl⟩
    refine ⟨5 / 28, by simp, ?_⟩
    rw [(Prod.mk.inj (h (dvd_mul_right 420 k))).2, show 5 * (420 * k) / 28 = 75 * k by omega]
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
