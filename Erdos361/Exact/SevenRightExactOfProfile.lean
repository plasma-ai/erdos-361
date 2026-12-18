module

public import Erdos361.Exact.SevenRightTransfer
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.SevenRightFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Both columns on the order-seven ramp at and above thirteen thirty-sixths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The same maximum occurs in the two columns, with different shifts. -/
def sevenRightCount (N n : ℕ) : ℕ :=
  max (n / 12 + 1) (sevenMoreCount N n)

variable {s : ℝ} (hc : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
  {P : ℝ → ℝ} {a : ℝ}, SevenRightData U S P a s → SevenRightShape U S P s)

include hc

/-- For a moving cutoff approaching the join, both rows can compete.
Above the join the strict progression count always attains the maximum. -/
theorem seven_right_moving_of_profile {M : ℕ → ℕ} (hl : 13 / 36 ≤ s) (hu : s < 2 / 5)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n →
      intervalMaximumSize (M n) n = sevenRightCount (M n) n + 2 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + sevenRightCount (M n) n + 1 ∧
      (13 / 36 < s → sevenRightCount (M n) n = sevenMoreCount (M n) n) := by
  filter_upwards [seven_right_stable hl hu hc hM, eventually_ge_atTop 1000000,
    hM.eventually (lt_mem_nhds (by linarith : 7 / 20 < s)), hM.eventually (gt_mem_nhds hu)]
    with n h hn hlo hhi
  intro hd h7
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  have h₁ : 7 * n ≤ 20 * M n := by exact_mod_cast (show 7 * (n : ℝ) ≤ 20 * M n by linarith)
  have h₂ : 5 * M n ≤ 2 * n := by exact_mod_cast (show 5 * (M n : ℝ) ≤ 2 * n by linarith)
  obtain ⟨hL, hH⟩ := seven_right_finite hd h7 hn h₁ h₂
    (fun A hA ha hs => (h hd A hA ha hs).imp_right And.right)
  refine ⟨hL, hH, fun hlt => Nat.add_right_cancel (hL.symm.trans ?_)⟩
  exact (seven_more_finite (by omega) h7 (by omega) h₁ (by omega)
    (fun A hA ha hs => (h hd A hA ha hs).resolve_right fun hh => hlt.ne hh.1.symm)).1

/-- Both floor cutoffs, including the distinct rounding of the
prefix used for the reflected column. -/
theorem seven_right_counts_of_profile (hl : 13 / 36 ≤ s) (hu : s < 2 / 5) :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n → ¬ 7 ∣ n →
      let M := ⌊s * n⌋₊
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal s n = sevenRightCount M n + 2 ∧
      maximumSizeReal (1 - s) n = n / 2 - N + sevenRightCount N n + 1 ∧
      (13 / 36 < s → sevenRightCount M n = sevenMoreCount M n ∧
        sevenRightCount N n = sevenMoreCount N n) := by
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [N, sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (by linarith : 0 ≤ 1 - s) (by linarith) n
  filter_upwards [seven_right_moving_of_profile hc hl hu hM,
    seven_right_moving_of_profile hc hl hu hN, eventually_gt_atTop 0] with n hlow hhigh hn
  intro hd h7
  have he : ⌊(1 - s) * n⌋₊ < n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact (Nat.floor_lt' hn.ne').mpr
      (by simpa using mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn')
  obtain ⟨h₁, -, hM'⟩ := hlow hd h7
  obtain ⟨-, h₂, hN'⟩ := hhigh hd h7
  rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at h₂
  exact ⟨h₁, h₂, fun h => ⟨hM' h, hN' h⟩⟩

omit hc in
/-- At the join both rounded prefixes satisfy the interval comparison. -/
theorem seven_right_join_of_profile
    (hjoin : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
      SevenRightData U S P a (13 / 36) → SevenRightShape U S P (13 / 36)) :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n → ¬ 7 ∣ n →
      maximumSizeReal (13 / 36) n = n / 12 + 3 ∧
      maximumSizeReal (23 / 36) n = n / 2 - (n - ⌊(23 / 36 : ℝ) * n⌋₊ - 1) + n / 12 + 2 := by
  filter_upwards [seven_right_counts_of_profile hjoin le_rfl (by norm_num),
    eventually_ge_atTop 60] with n h hn
  intro hd h7
  obtain ⟨h₁, h₂, -⟩ := h hd h7
  rw [show (1 : ℝ) - 13 / 36 = 23 / 36 by norm_num] at h₂
  have hfloor (i : ℕ) : ⌊(i : ℝ) / 36 * n⌋₊ = i * n / 36 := by
    rw [div_mul_eq_mul_div, ← Nat.cast_mul]
    simpa using Nat.floor_div_eq_div (K := ℝ) (i * n) 36
  rw [h₁, h₂, show ⌊(13 : ℝ) / 36 * n⌋₊ = 13 * n / 36 by simpa using hfloor 13,
    show ⌊(23 : ℝ) / 36 * n⌋₊ = 23 * n / 36 by simpa using hfloor 23]
  unfold sevenRightCount sevenMoreCount
  omega

omit hc in
/-- At the join the interval can increase the progression count
by a bounded amount. Both choices have the same linear estimate. -/
private theorem seven_right_linear (hl : 13 / 36 ≤ s) (hu : s < 2 / 5)
    {n X : ℕ} (hd : 60 ∣ n) (hn : 72 ≤ n) (hX : |(X : ℝ) - s * n| ≤ 2) :
    |((sevenRightCount X n + 2 : ℕ) : ℝ) - (3 * s / 7 - 1 / 14) * n| ≤ 5 ∧
    |((n / 2 - X + sevenRightCount X n + 1 : ℕ) : ℝ) - (3 / 7 - 4 * s / 7) * n| ≤ 5 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hX
  have hn' : (72 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 13 * n ≤ 36 * X + 72 := by
    exact_mod_cast (show 13 * (n : ℝ) ≤ 36 * X + 72 by
      linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)])
  have h₂ : 2 * X ≤ n := by
    exact_mod_cast (show 2 * (X : ℝ) ≤ n by
      linarith [mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)])
  let R := sevenRightCount X n
  have hb : 6 * (X : ℝ) ≤ 14 * R + n + 36 ∧ 14 * (R : ℝ) + n ≤ 6 * X + 26 := by
    exact_mod_cast (show 6 * X ≤ 14 * R + n + 36 ∧ 14 * R + n ≤ 6 * X + 26 by
      unfold R sevenRightCount sevenMoreCount
      omega)
  have he : 2 * ((n / 2 : ℕ) : ℝ) = n := by
    exact_mod_cast (show 2 * (n / 2) = n by omega)
  rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (show X ≤ n / 2 by omega)]
  constructor
  · exact abs_le.mpr ⟨by linarith only [hlo, hb.1], by linarith only [hhi, hb.2]⟩
  · exact abs_le.mpr ⟨by linarith only [hhi, he, hb.1], by linarith only [hlo, he, hb.2]⟩

theorem square_root_seven_right_of_profile (hl : 13 / 36 ≤ s) (hu : s < 2 / 5) :
    SquareRootBound s (fun n => 60 ∣ n ∧ ¬ 7 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 60 ∣ n ∧ ¬ 7 ∣ n) := by
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{3 * s / 7 - 1 / 14}, 5, ?_⟩
    filter_upwards [seven_right_counts_of_profile hc hl hu, eventually_ge_atTop 72] with n h hn
    rintro ⟨hd, h7⟩
    refine ⟨3 * s / 7 - 1 / 14, by simp, ?_⟩
    rw [(h hd h7).1]
    exact (seven_right_linear hl hu hd hn (Shared.abs_floor_sub_le (by linarith) n)).1
  · refine ⟨{3 / 7 - 4 * s / 7}, 5, ?_⟩
    filter_upwards [seven_right_counts_of_profile hc hl hu, eventually_ge_atTop 72] with n h hn
    rintro ⟨hd, h7⟩
    refine ⟨3 / 7 - 4 * s / 7, by simp, ?_⟩
    have hN := Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
    rw [sub_sub_cancel] at hN
    rw [(h hd h7).2.1]
    exact (seven_right_linear hl hu hd hn hN).2

end Erdos361.Reciprocal
