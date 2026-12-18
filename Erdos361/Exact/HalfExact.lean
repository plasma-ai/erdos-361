module

public import Erdos361.Exact.HalfUpper
public import Mathlib.Data.Nat.Sqrt
public import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.HalfStability
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact counts near one half on multiples of six

For integer endpoints M with M/n tending to a fixed point of the open
interval, use the triangular correction at the actual endpoint. This
retains changes of order one at and just below the midpoint.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The largest L whose triangular number is at most z. -/
def triangularInverse (z : ℕ) : ℕ :=
  (Nat.sqrt (8 * z + 1) - 1) / 2

theorem triangularInverse_spec (z : ℕ) :
    let L := triangularInverse z
    L * (L + 1) / 2 ≤ z ∧ z < (L + 1) * (L + 2) / 2 := by
  let L := triangularInverse z
  have hs := Nat.sqrt_pos.mpr (show 0 < 8 * z + 1 by omega)
  have hlo : 2 * L + 1 ≤ Nat.sqrt (8 * z + 1) := by unfold L triangularInverse; omega
  have hhi : Nat.sqrt (8 * z + 1) < 2 * (L + 1) + 1 := by unfold L triangularInverse; omega
  have hlow : L * (L + 1) ≤ 2 * z := by linarith only [Nat.le_sqrt.mp hlo]
  have hhigh : 2 * z < (L + 1) * (L + 2) := by linarith only [Nat.sqrt_lt.mp hhi]
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self (L + 1)
  change (L + 1) * (L + 2) = j + j at hj
  change L * (L + 1) / 2 ≤ z ∧ z < (L + 1) * (L + 2) / 2
  omega

private theorem triangularInverse_le (z : ℕ) : triangularInverse z ≤ z := by
  have hlo := (triangularInverse_spec z).1
  by_cases hz : triangularInverse z = 0
  · omega
  have := Nat.mul_le_mul_left (triangularInverse z) (show 2 ≤ triangularInverse z + 1 by omega)
  omega

/-- The exact count at every sequence of endpoints approaching a fixed
ratio in the open band. Natural subtraction makes the correction zero
above the midpoint. -/
theorem half_exact {c : ℝ} {M : ℕ → ℕ} (hc : 17 / 36 < c) (hch : c < 19 / 36)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 6 ∣ n → intervalMaximumSize (M n) n =
      min (M n) (n / 2) - n / 3 + 1 + triangularInverse (n - 2 * M n) := by
  have hstab := half_stability (M := M) hc hch hM
  filter_upwards [hstab, hM.eventually (lt_mem_nhds hc), hM.eventually (gt_mem_nhds hch),
    eventually_gt_atTop 0] with n hstable hlow hhigh hnpos
  intro hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hleft : 17 * n ≤ 36 * M n := by
    exact_mod_cast (show 17 * (n : ℝ) ≤ 36 * M n by linarith [(lt_div_iff₀ hnR).mp hlow])
  have hright : 36 * M n ≤ 19 * n := by
    exact_mod_cast (show 36 * (M n : ℝ) ≤ 19 * n by linarith [(div_lt_iff₀ hnR).mp hhigh])
  obtain ⟨hlo, hhi⟩ := triangularInverse_spec (n - 2 * M n)
  have hsmall := triangularInverse_le (n - 2 * M n)
  exact half_interval_eq_of_stability hn hleft hright (by omega) hlo hhi (hstable hn)

/-- The fixed real cutoff version with the same rounding as the catalog. -/
theorem maximumSizeReal_half_exact {c : ℝ} (hc : 17 / 36 < c) (hch : c < 19 / 36) :
    ∀ᶠ n in atTop, 6 ∣ n → maximumSizeReal c n =
      min ⌊c * n⌋₊ (n / 2) - n / 3 + 1 + triangularInverse (n - 2 * ⌊c * n⌋₊) := by
  have hM : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) atTop (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (show 0 ≤ c by linarith)))
  exact half_exact (M := fun n => ⌊c * n⌋₊) hc hch hM

/-- The strict and inclusive reciprocal cutoffs agree eventually on
multiples of six. Moving one place left adds exactly one low term. -/
theorem half_endpoints :
    ∀ᶠ n : ℕ in atTop, 6 ∣ n →
      strictMaximumSize 2 n = n / 6 + 1 ∧ maximumSize (1 / 2) n = n / 6 + 1 := by
  have hM (b : ℕ) (hb : b ≤ 1) :
      Tendsto (fun n : ℕ => (((n - b) / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    filter_upwards with n
    have hlo : (n : ℝ) ≤ 2 * (((n - b) / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show n ≤ 2 * ((n - b) / 2) + 2 by omega)
    have hhi : 2 * (((n - b) / 2 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (show 2 * ((n - b) / 2) ≤ n by omega)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have strict := half_exact (M := fun n => (n - 1) / 2)
    (by norm_num) (by norm_num) (hM 1 le_rfl)
  have incl := half_exact (M := fun n => (n - 0) / 2)
    (by norm_num) (by norm_num) (hM 0 (by decide))
  filter_upwards [strict, incl, eventually_gt_atTop 0] with n hs hi hnpos
  intro hn
  have he := maximumSize_eq_intervalMaximumSize 2 n
  rw [Nat.cast_ofNat] at he
  rw [strictMaximumSize_eq_intervalMaximumSize, he, hs hn]
  have hi' := hi hn
  simp only [Nat.sub_zero] at hi'
  have htwo : triangularInverse 2 = 1 := by
    rw [triangularInverse, ← (Nat.eq_sqrt.mpr (show 4 * 4 ≤ 8 * 2 + 1 ∧
      8 * 2 + 1 < (4 + 1) * (4 + 1) by decide))]
  rw [hi', show n - 2 * ((n - 1) / 2) = 2 by omega,
    show n - 2 * (n / 2) = 0 by omega, htwo,
    show triangularInverse 0 = 0 by simp [triangularInverse]]
  omega

/-- On this progression the correction to the leading term 22t grows
with the integer square root of 48t + 1. -/
theorem twelve_twenty_fifths_exact :
    ∀ᶠ t : ℕ in atTop, maximumSizeReal (12 / 25) (150 * t) =
      22 * t + 1 + (Nat.sqrt (48 * t + 1) - 1) / 2 := by
  have h := maximumSizeReal_half_exact (c := 12 / 25) (by norm_num) (by norm_num)
  have ht : Tendsto (fun t : ℕ => 150 * t) atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ 150 * t by omega) tendsto_id
  filter_upwards [ht.eventually h] with t heq
  have hcut : (12 / 25 : ℝ) * (↑(150 * t : ℕ) : ℝ) = ↑(72 * t : ℕ) := by
    push_cast
    ring
  rw [heq (by omega), hcut, Nat.floor_natCast, triangularInverse,
    show 8 * (150 * t - 2 * (72 * t)) + 1 = 48 * t + 1 by omega]
  omega

end Erdos361.Reciprocal
