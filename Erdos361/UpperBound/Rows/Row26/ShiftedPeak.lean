module

public import Erdos361.UpperBound.Rows.Row26.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: the peak of the shifted reverse allocation

For
`0 < a ≤ A = 133/5720` and `K = ⌊s/a⌋`, the shifted allocation
`min ((K+1)θa, Kθa + (s - 1/6 - (3K-2)a/6)_+)` with `θ = 24/133` is at most `R13 s`. Here
`K ≥ 13` because `s ≥ 13 A`. Without a trim the allocation is at most `Kθa ≤ sθ ≤ R13 s`;
with one, the minimum of the increasing first term and the decreasing second term is at most
their crossing value `(K+1)θ(6s-1)/(3K-2+6θ)`, which decreases in `K` and is below `R13 s` at
`K = 13`.
-/

@[expose] public section

namespace Erdos361.Row26

/-- **Shifted peak.** On the row-26 interval with `0 < a ≤ A`, the shifted reverse allocation
at `K = ⌊s/a⌋` is at most `R13 s`. -/
theorem shifted_peak {s a : ℝ} (hs₁ : 133 / 440 ≤ s) (hs₂ : s ≤ 11 / 36) (ha₀ : 0 < a)
    (ha : a ≤ 133 / 5720) :
    min ((⌊s / a⌋₊ + 1) * (24 / 133) * a)
      (⌊s / a⌋₊ * (24 / 133) * a + max 0 (s - 1 / 6 - (3 * ⌊s / a⌋₊ - 2) * a / 6)) ≤
      bound s := by
  set K : ℕ := ⌊s / a⌋₊
  have hKs : (K : ℝ) * a ≤ s := by
    have h : (K : ℝ) ≤ s / a := Nat.floor_le (div_nonneg (by linarith only [hs₁]) ha₀.le)
    rwa [le_div_iff₀ ha₀] at h
  have hK : (13 : ℝ) ≤ K := by
    have h : (13 : ℕ) ≤ K := Nat.le_floor (by
      rw [le_div_iff₀ ha₀]
      push_cast
      linarith only [hs₁, ha])
    exact_mod_cast h
  unfold bound
  by_cases htrim : s - 1 / 6 - (3 * (K : ℝ) - 2) * a / 6 ≤ 0
  · rw [max_eq_left htrim]
    refine (min_le_right _ _).trans ?_
    linarith only [hKs, hs₁]
  · rw [max_eq_right (le_of_not_ge htrim)]
    by_contra! h
    obtain ⟨hX, hY⟩ := lt_min_iff.mp h
    have hc₁ : (0 : ℝ) < (3 * K - 2) / 6 - K * (24 / 133) := by linarith only [hK]
    have hc₂ : (0 : ℝ) < (K + 1) * (24 / 133) := by linarith only [hK]
    have hslope : (0 : ℝ) ≤ 3 * ((4 * s - 1 / 2) / 13) - 24 / 133 * (6 * s - 1) := by
      linarith only [hs₂]
    nlinarith [mul_lt_mul_of_pos_left hX hc₁, mul_lt_mul_of_pos_left hY hc₂,
      mul_nonneg (sub_nonneg.mpr hK) hslope]

end Erdos361.Row26
