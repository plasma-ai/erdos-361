module

public import Erdos361.Exact.BandCount
public import Erdos361.Exact.HalfExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact counts below a reciprocal from vanishing hole density

The ratio (k+2)/(k+1)² is where the width of the upper interval
equals the gap n - kM. A positive margin absorbs the finite losses
from holes, and ensures the two intervals of the witness are disjoint.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The finite margin alone guarantees that the triangular correction
fits strictly below the high interval. -/
theorem band_fits {k n M u L : ℕ}
    (hk : 2 ≤ k) (hn : n = (k + 1) * u) (hkm : k * M ≤ n)
    (hroom : (k + 1) ^ 5 + u + (n - k * M) ≤ M)
    (hlo : L * (L + 1) / 2 < n - k * M + (k - 1) * k / 2) :
    k ≤ M ∧ u ≤ M ∧ L ≤ u - (k + 1) / 2 := by
  have hMu : M ≤ u + u := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    rw [Nat.mul_add]
    rw [Nat.succ_mul] at hn
    have := Nat.le_mul_of_pos_left u (show 0 < k by omega)
    omega
  have htri : L ≤ L * (L + 1) / 2 := by
    by_cases h : L = 0
    · omega
    have := Nat.mul_le_mul_left L (show 2 ≤ L + 1 by omega)
    omega
  have hbound : k * k + k ≤ (k + 1) ^ 5 := by
    linarith only [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3),
      Nat.zero_le (k ^ 4), Nat.zero_le (k ^ 5)]
  have := Nat.mul_le_mul_right k (Nat.sub_le k 1)
  omega

theorem band_margin {k : ℕ} {c : ℝ} {M : ℕ → ℕ}
    (hc : ((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2 < c)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, (k + 1) ∣ n → k * M n ≤ n →
      ∀ H : ℕ, (H : ℝ) < ε * n → (k + 1) ^ 5 * (H + 1) + n / (k + 1) + (n - k * M n) ≤ M n := by
  let R := ((k : ℝ) + 1) ^ 2
  let D := (k : ℝ) + 2
  let Q := ((k : ℝ) + 1) ^ 6
  have hQ : 0 < Q := by unfold Q; positivity
  have hR : 0 < R := by unfold R; positivity
  have hgap : 0 < R * c - D := sub_pos.mpr (by rw [mul_comm]; exact (div_lt_iff₀ hR).mp hc)
  let ε := (R * c - D) / 2 / Q
  have hε : 0 < ε := div_pos (half_pos hgap) hQ
  have hεQ : ε * Q = (R * c - D) / 2 := div_mul_cancel₀ _ hQ.ne'
  have htarget : D + ε * Q < R * c := by linarith
  have hone := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [(hM.const_mul R).eventually (lt_mem_nhds htarget),
    hone.eventually (gt_mem_nhds (half_pos hε)), eventually_gt_atTop 0] with n hlo hhi hn
  intro hd hkm H hH
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← mul_div_assoc, lt_div_iff₀ hnR] at hlo
  have hsum : (H : ℝ) + 1 ≤ ε * n := by linarith [(div_lt_iff₀ hnR).mp hhi]
  have hbound : (k + 2) * n + (k + 1) ^ 6 * (H + 1) ≤ (k + 1) ^ 2 * M n := by
    have h : D * n + Q * ((H : ℝ) + 1) ≤ R * M n := by
      linarith only [hlo, mul_le_mul_of_nonneg_left hsum hQ.le]
    unfold D Q R at h
    exact_mod_cast h
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
  linarith only [Nat.mul_div_cancel' hd, hbound,
    congrArg ((k + 1) * ·) (Nat.sub_add_cancel hkm)]

/-- On any family P of targets with vanishing hole density, the exact
count follows uniformly for sufficiently large targets in the family. -/
theorem band_exact_of_stability {k : ℕ} {c : ℝ} {M : ℕ → ℕ} {P : ℕ → Prop}
    (hk : 2 ≤ k) (hc : ((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2 < c)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c))
    (hstable : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, P n →
      ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n → M n - n / (k + 1) ≤ A.card →
        ((Finset.Ioc (n / (k + 1)) (M n) \ A).card : ℝ) < ε * n) :
    ∀ᶠ n in atTop, P n → k + 1 ∣ n → k * M n ≤ n →
      intervalMaximumSize (M n) n = M n - n / (k + 1) + (k + 1) / 2 +
        triangularInverse (n - k * M n + (k - 1) * k / 2 - 1) := by
  obtain ⟨ε, hε, hmargin⟩ := band_margin hc hM
  filter_upwards [hmargin, hstable ε hε, eventually_gt_atTop 0] with n hm hs hn
  intro hP hd hkm
  have htarget := (Nat.mul_div_cancel' hd).symm
  have hroom := hm hd hkm 0 (by rw [Nat.cast_zero]; positivity)
  rw [zero_add, Nat.mul_one] at hroom
  have hpos : 0 < (k - 1) * k / 2 := by
    have := Nat.le_mul_of_pos_left k (show 0 < k - 1 by omega)
    omega
  let L := triangularInverse (n - k * M n + (k - 1) * k / 2 - 1)
  obtain ⟨hlo, hhi⟩ := triangularInverse_spec (n - k * M n + (k - 1) * k / 2 - 1)
  have hlow : L * (L + 1) / 2 < n - k * M n + (k - 1) * k / 2 := by unfold L; omega
  obtain ⟨hcut, hu, hsmall⟩ := band_fits hk htarget hkm hroom hlow
  exact band_eq_of_stability hk htarget hcut hu hkm hsmall hlow (by omega)
    fun A hA ha hsize => hm hd hkm _ (hs hP A hA ha hsize)

end Erdos361.Reciprocal
