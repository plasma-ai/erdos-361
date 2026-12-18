module

public import Erdos361.Exact.FinalControl
import Erdos361.Exact.FinalSwitchApprox
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith

/-!
# Competitive prefixes at the last two switches

Compare both columns to the same prefix mass. In the reflected
column allow one term for each complementary pair and the midpoint.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem final_competitive_bounds {s : ℝ} {n : ℕ}
    (hl : 3 / 7 < s) (hu : s < 4 / 9) (hd : 420 ∣ n) (hn : 1000 ≤ n) :
    let N := n - ⌊(1 - s) * n⌋₊ - 1
    2 * N + 1 ≤ n ∧
      finalMass s n * n ≤ ((finalSwitchCounts s n).1 : ℝ) + 20 ∧
      finalMass s n * n + ((n / 2 - N : ℕ) : ℝ) ≤ ((finalSwitchCounts s n).2 : ℝ) + 20 := by
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
  rw [sub_sub_cancel] at h
  change |(N : ℝ) - s * n| ≤ 2 at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hN : 2 * N + 1 ≤ n := by
    have ht := mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)
    exact_mod_cast (show 2 * (N : ℝ) + 1 ≤ n by linarith)
  refine ⟨hN, ?_⟩
  have hpair : ((n / 2 - N : ℕ) : ℝ) ≤ (1 / 2 - s) * n + 2 := by
    rw [Nat.cast_sub (by omega : N ≤ n / 2)]
    have h2 : 2 * ((n / 2 : ℕ) : ℝ) = n := by exact_mod_cast (show 2 * (n / 2) = n by omega)
    linarith
  have hb : 3 / 28 * (n : ℝ) ≤ ((3 * n / 28 + 3 : ℕ) : ℝ) + 20 ∧
      3 / 28 * (n : ℝ) + ((n / 2 - N : ℕ) : ℝ) ≤
        ((n / 2 - N + 3 * n / 28 + 2 : ℕ) : ℝ) + 20 := by
    have h28 : 28 * ((3 * n / 28 : ℕ) : ℝ) = 3 * n := by
      exact_mod_cast (show 28 * (3 * n / 28) = 3 * n by omega)
    simp only [Nat.cast_add, Nat.cast_ofNat]
    constructor <;> linarith
  unfold finalMass finalSwitchCounts
  dsimp only
  by_cases h11 : 11 ∣ n
  · rw [ite_eq_left h11, ite_eq_left h11]
    by_cases hs : s < 37 / 84
    · rw [ite_eq_left hs, max_eq_left (by linarith : s - 1 / 3 ≤ 3 / 28)]
      exact hb
    rw [ite_eq_right hs, max_eq_right (by linarith : 3 / 28 ≤ s - 1 / 3)]
    let M := ⌊s * n⌋₊
    have hi : (s - 1 / 3) * n ≤
        ((M - n / 3 + 1 + triangularInverse (n - 2 * M) : ℕ) : ℝ) + 20 := by
      have h3 : 3 * ((n / 3 : ℕ) : ℝ) = n := by exact_mod_cast (show 3 * (n / 3) = n by omega)
      have ht : s * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm : (M : ℝ) ≤ ((M - n / 3 + 1 + triangularInverse (n - 2 * M) : ℕ) : ℝ) +
          (n / 3 : ℕ) := by
        exact_mod_cast (show M ≤ M - n / 3 + 1 + triangularInverse (n - 2 * M) + n / 3 by omega)
      linarith
    have h6 : 6 * ((n / 6 : ℕ) : ℝ) = n := by exact_mod_cast (show 6 * (n / 6) = n by omega)
    split <;> refine ⟨hi, ?_⟩ <;> simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] <;>
      linarith only [hpair, h6]
  · rw [ite_eq_right h11, ite_eq_right h11]
    by_cases hs : s ≤ 61 / 140
    · rw [ite_eq_left hs, max_eq_left (by linarith : (5 * s - 1) / 11 ≤ 3 / 28)]
      exact hb
    rw [ite_eq_right hs, max_eq_right (by linarith : 3 / 28 ≤ (5 * s - 1) / 11)]
    obtain ⟨h₁, h₂⟩ := final_eleven_approx hl hu hd hn
    exact ⟨by linarith only [(abs_le.mp h₁).1], by linarith only [(abs_le.mp h₂).1, hpair]⟩

/-- Reaching the lower count suffices for the prefix mass bound. -/
theorem final_competitive_lower {s : ℝ} {n : ℕ} {A : Finset ℕ}
    (hl : 3 / 7 < s) (hu : s < 4 / 9) (hd : 420 ∣ n) (hn : 1000 ≤ n)
    (hs : (finalSwitchCounts s n).1 ≤ A.card) : FinalCompetitive s n A :=
  (final_competitive_bounds hl hu hd hn).2.1.trans (add_le_add_left (Nat.cast_le.mpr hs) _)

/-- Pairing above the strict prefix leaves the same mass bound there. -/
theorem final_competitive_high {s : ℝ} {n : ℕ} {A : Finset ℕ}
    (hl : 3 / 7 < s) (hu : s < 4 / 9) (hd : 420 ∣ n) (hn : 1000 ≤ n)
    (hA : A ⊆ Icc 1 ⌊(1 - s) * n⌋₊) (ha : Avoids A n)
    (hs : (finalSwitchCounts s n).2 ≤ A.card) :
    FinalCompetitive s n (A ∩ Icc 1 (n - ⌊(1 - s) * n⌋₊ - 1)) := by
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : ⌊(1 - s) * n⌋₊ < n := (Nat.floor_lt' (by omega : n ≠ 0)).mpr
    (by simpa using mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn')
  obtain ⟨hN, _, hbound⟩ := final_competitive_bounds hl hu hd hn
  have hp := outer_pairs hN (show A ⊆ Icc 1 (n - N - 1) by
    rw [show n - N - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega]
    exact hA) ha
  have hs' : ((finalSwitchCounts s n).2 : ℝ) ≤ ((A ∩ Icc 1 N).card : ℝ) +
      ((n / 2 - N : ℕ) : ℝ) := by
    exact_mod_cast hs.trans ((Nat.le_add_right _ _).trans hp)
  unfold FinalCompetitive
  linarith only [hbound, hs']

end Erdos361.Reciprocal
