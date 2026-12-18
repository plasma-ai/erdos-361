module

public import Erdos361.Exact.FinalSwitchLower
import Erdos361.Exact.FinalBandRank
import Erdos361.Exact.FinalBandShape
import Erdos361.Exact.FinalInterval
import Erdos361.Exact.FinalNine
import Mathlib.Tactic.Linarith

/-!
# The band and interval alternatives at the final switches

At 37/84 the interval wins below and the three bands win above.
The reflected prefix ends one site before 37n/84 in this case.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The three alternatives controlled by a dense interval of sites. -/
def FinalLocalDense (s : ℝ) (n N : ℕ) (C : Finset ℕ) : Prop :=
  ((if 11 ∣ n then s ≤ 37 / 84 else s ≤ 61 / 140) ∧
    10 ^ 20 * (Ioc (n / 8) (n / 7) \ C).card ≤ n) ∨
  (11 ∣ n ∧ 37 / 84 ≤ s ∧ 10 ^ 20 * (Ioc (n / 10) (n / 9) \ C).card ≤ n) ∨
  (11 ∣ n ∧ 37 / 84 ≤ s ∧ 10 ^ 20 * (Ioc (n / 3) N \ C).card ≤ n)

private theorem final_local_gain {n M : ℕ} (hn : 10 ^ 20 ≤ n) (hu : 9 * M ≤ 4 * n) :
    2 ≤ triangularInverse (n - 2 * M) := by
  have h := (triangularInverse_spec (n - 2 * M)).2
  by_contra! hlt
  have hmul := Nat.mul_le_mul (show triangularInverse (n - 2 * M) + 1 ≤ 2 by omega)
    (show triangularInverse (n - 2 * M) + 2 ≤ 3 by omega)
  omega

private theorem final_local_right {s : ℝ} {n : ℕ} (h11 : 11 ∣ n) (hs : 37 / 84 ≤ s) :
    (finalSwitchCounts s n).1 =
      ⌊s * n⌋₊ - n / 3 + 1 + triangularInverse (n - 2 * ⌊s * n⌋₊) ∧
      n / 6 + 1 ≤ (finalSwitchCounts s n).2 := by
  unfold finalSwitchCounts
  dsimp only
  rw [ite_eq_left h11, ite_eq_right hs.not_gt]
  split <;> exact ⟨rfl, by dsimp; omega⟩

/-- The lower comparison includes the triangular gain at the switch. -/
theorem final_local_lower {s : ℝ} {n : ℕ} {A : Finset ℕ}
    (hl : 3 / 7 < s) (hu : s < 4 / 9) (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hA : A ⊆ Icc 1 ⌊s * n⌋₊) (ha : Avoids A n)
    (hshape : FinalLocalDense s n ⌊s * n⌋₊ A) : A.card ≤ (finalSwitchCounts s n).1 := by
  let M := ⌊s * n⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM : 9 * M ≤ 4 * n := by
    have hf : (M : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
    exact_mod_cast (show 9 * (M : ℝ) ≤ 4 * n by linarith [mul_lt_mul_of_pos_right hu hn'])
  have hM' (hs : 37 / 84 ≤ s) : 37 * n ≤ 84 * M := by
    have hf : s * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have h : 37 * n < 84 * (M + 1) := by exact_mod_cast
      (show 37 * (n : ℝ) < 84 * ((M : ℝ) + 1) by linarith [mul_le_mul_of_nonneg_right hs hn'.le])
    omega
  have hgain := final_local_gain hn hM
  have hD : 1200 ≤ n / 100000 := by omega
  change A ⊆ Icc 1 M at hA
  change FinalLocalDense s n M A at hshape
  rcases hshape with ⟨hs, h⟩ | ⟨h11, hs, h⟩ | ⟨h11, hs, h⟩
  · have hc := final_band_local hd hA (by omega) ha hD (by omega)
    have hb := final_band_rank_upper (D := n / 100000) hd (by omega) (by omega) ha hc
    by_cases h11 : 11 ∣ n
    · by_cases ht : s < 37 / 84
      · simpa only [finalSwitchCounts, ite_eq_left h11, ite_eq_left ht] using hb
      rw [(final_local_right h11 (le_of_not_gt ht)).1]
      have := hM' (le_of_not_gt ht)
      change A.card ≤ M - n / 3 + 1 + triangularInverse (n - 2 * M)
      omega
    · rw [ite_eq_right h11] at hs
      simpa only [finalSwitchCounts, ite_eq_right h11, ite_eq_left hs] using hb
  · have hb := final_nine_upper (by omega) hA ha (hM' hs) hM hD (by omega) (by omega)
    rw [(final_local_right h11 hs).1]
    change A.card ≤ M - n / 3 + 1 + triangularInverse (n - 2 * M)
    omega
  · rw [(final_local_right h11 hs).1]
    have := hM' hs
    exact final_interval_upper (N := M) (by omega) (by omega) (by omega) hA ha (by omega)

/-- In the upper column the three bands contribute two extra sites
over the interval at the switch. -/
theorem final_local_high {s : ℝ} {n : ℕ} {A : Finset ℕ}
    (hl : 3 / 7 < s) (hu : s < 4 / 9) (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hA : A ⊆ Icc 1 ⌊(1 - s) * n⌋₊) (ha : Avoids A n)
    (hshape : FinalLocalDense s n (n - ⌊(1 - s) * n⌋₊ - 1)
      (A ∩ Icc 1 (n - ⌊(1 - s) * n⌋₊ - 1))) : A.card ≤ (finalSwitchCounts s n).2 := by
  let H := ⌊(1 - s) * n⌋₊
  let N := n - H - 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hf : (H : ℝ) ≤ (1 - s) * n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
  have ht : (1 - s) * n < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 7 * H < 4 * n := by exact_mod_cast
    (show 7 * (H : ℝ) < 4 * n by linarith [mul_lt_mul_of_pos_right hl hn'])
  have hhi : 5 * n < 9 * (H + 1) := by exact_mod_cast
    (show 5 * (n : ℝ) < 9 * ((H : ℝ) + 1) by linarith [mul_lt_mul_of_pos_right hu hn'])
  have hN : 3 * n ≤ 7 * N := by unfold N; omega
  have hN' : 9 * N ≤ 4 * n := by unfold N; omega
  have hH (hs : 37 / 84 ≤ s) : 84 * H ≤ 47 * n := by exact_mod_cast
    (show 84 * (H : ℝ) ≤ 47 * n by linarith [mul_le_mul_of_nonneg_right hs hn'.le])
  have hD : 1200 ≤ n / 100000 := by omega
  have hA' : A ⊆ Icc 1 (n - N - 1) := by
    rw [show n - N - 1 = H by unfold N; omega]
    exact hA
  have holes (B : Finset ℕ) : (B \ A).card ≤ (B \ (A ∩ Icc 1 N)).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl B) inter_subset_left)
  change FinalLocalDense s n N (A ∩ Icc 1 N) at hshape
  rcases hshape with ⟨hs, h⟩ | ⟨h11, hs, h⟩ | ⟨h11, hs, h⟩
  · have hc : Avoids (A ∩ Icc 1 N) n := fun B hB =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
    have hlocal := final_band_local hd (N := N) inter_subset_right (by omega) hc hD (by omega)
    have hb := final_band_rank_upper_high (N := N) (D := n / 100000) hd
      (by omega) (by omega) ha (by omega) hA' hlocal
    by_cases h11 : 11 ∣ n
    · rw [ite_eq_left h11] at hs
      rcases hs.eq_or_lt with he | hs
      · have := hH he.ge
        have hcount : A.card ≤ n / 6 + 3 := by unfold N at hb; omega
        simpa only [finalSwitchCounts, ite_eq_left h11, ite_eq_right he.ge.not_gt,
          ite_eq_left he] using hcount
      · simpa only [finalSwitchCounts, ite_eq_left h11, ite_eq_left hs] using hb
    · rw [ite_eq_right h11] at hs
      simpa only [finalSwitchCounts, ite_eq_right h11, ite_eq_left hs] using hb
  · have := holes (Ioc (n / 10) (n / 9))
    exact (final_nine_high_upper (by omega) hA ha (hH hs) hD (by omega) (by omega)).trans
      (final_local_right h11 hs).2
  · have := holes (Ioc (n / 3) N)
    exact (final_interval_upper_high (by omega) hN (by omega) hA' ha (by omega)).trans
      (final_local_right h11 hs).2

end Erdos361.Reciprocal
