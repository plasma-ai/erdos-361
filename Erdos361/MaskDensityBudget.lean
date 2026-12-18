module

public import Erdos361.Definitions
import Mathlib.Tactic.Linarith

public section

namespace Erdos361

/-- Converting the trimming and rounding losses to density costs at most the
fractional cutoff, the light-cell and boundary losses, and `D/n` for the grid. -/
theorem maximumSize_div_le_rounded_mask {c a : ℚ} {n A B D : ℕ} {θ β ε : ℝ}
    (hn : 0 < n) (ha : 0 ≤ a)
    (htrim : maximumSize c n ≤ A + ⌊a * n⌋₊ + D)
    (hmask : (A : ℝ) ≤ B + θ * n + β * n)
    (hbudget : (a : ℝ) + θ + β + D / n ≤ ε) :
    (maximumSize c n : ℝ) / n ≤ B / n + ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfloor : (⌊a * n⌋₊ : ℚ) ≤ a * n := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg n))
  have hfloor' : ((⌊a * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤ (a : ℝ) * n := by exact_mod_cast hfloor
  have htrim' : (maximumSize c n : ℝ) ≤ A + ((⌊a * (n : ℚ)⌋₊ : ℕ) : ℝ) + D := by
    exact_mod_cast htrim
  have hcst : ((a : ℝ) + θ + β) * n + D ≤ ε * n := by
    simpa only [add_mul, div_mul_cancel₀ _ hn'.ne'] using mul_le_mul_of_nonneg_right hbudget hn'.le
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  linarith [show ((a : ℝ) + θ + β) * n = (a : ℝ) * n + θ * n + β * n by ring]

/-- With a strict positive margin in the density budget, one common lower
cutoff on the target absorbs all losses at the endpoints of the grid. -/
theorem exists_cutoff_for_rounded_density (c a : ℚ) (D : ℕ) (θ β ε : ℝ)
    (ha : 0 ≤ a) (hmargin : (a : ℝ) + θ + β < ε) :
    ∃ N > 0, ∀ n ≥ N, ∀ A B : ℕ,
      maximumSize c n ≤ A + ⌊a * n⌋₊ + D →
      (A : ℝ) ≤ B + θ * n + β * n → (maximumSize c n : ℝ) / n ≤ B / n + ε := by
  let δ := ε - (a + θ + β)
  have hδ : 0 < δ := sub_pos.mpr hmargin
  obtain ⟨N, hN⟩ := exists_nat_gt ((D : ℝ) / δ)
  have hNpos : 0 < N := by exact_mod_cast (div_nonneg (Nat.cast_nonneg D) hδ.le).trans_lt hN
  refine ⟨N, hNpos, ?_⟩
  intro n hn A B htrim hmask
  have hnpos := hNpos.trans_le hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hsmall : (D : ℝ) / n ≤ δ := (div_le_comm₀ hn' hδ).mpr (hN.le.trans (by exact_mod_cast hn))
  exact maximumSize_div_le_rounded_mask hnpos ha htrim hmask (by dsimp [δ] at hsmall; linarith)

end Erdos361
