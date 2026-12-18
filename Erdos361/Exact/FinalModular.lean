module

public import Erdos361.Exact.FinalModularCutoff
import Erdos361.Exact.FinalRampEdgeOrder
import Mathlib.Tactic.Linarith

/-!
# The modular alternatives of a competitive prefix

A competitive prefix supplies enough short representatives for
the edge bound. The resulting restrictions also hold above the
prefix in the reflected column.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem final_modular_edge {s : ℝ} {n N : ℕ} {A C : Finset ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n) (ha : Avoids A n)
    (hlo : 3 * n < 7 * (N + 1)) (hhi : 9 * N < 4 * n) (hcut : (N : ℝ) ≤ s * n)
    (hC : C ⊆ Icc 1 N) (hCA : C ⊆ A)
    (hc : FinalCompetitive s n C) (hshape : FinalModular s n N C) :
    FinalModularEdge s n A := by
  have holes (B : Finset ℕ) : (B \ A).card ≤ (B \ C).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl B) hCA)
  unfold FinalCompetitive finalMass at hc
  rcases hshape with ⟨h11, hs, h⟩ | ⟨h11, rfl, h13, h⟩
  · rw [ite_eq_right h11] at hc
    have hmass := (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n)).trans hc
    have hsize : 5 * N ≤ 11 * C.card + n + 220 := by exact_mod_cast
      (show 5 * (N : ℝ) ≤ 11 * C.card + n + 220 by linarith only [hcut, hmass])
    have he : 10 * (n / 10) = n := by omega
    have := holes (multiplesInInterval N 11)
    refine Or.inl ⟨h11, hs, ?_⟩
    exact final_ramp_edge (r := 10) (v := n / 10) (Or.inl rfl) (by rw [he]; exact h11)
      (by omega) (by omega) (by rw [he]; exact ha)
      (by rw [show 10 + 1 = 11 by rfl]; omega) hC hCA (by omega)
  · rw [ite_eq_left h11] at hc
    have hmass := (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)).trans hc
    have hsize : 24 * N ≤ 52 * C.card + 5 * n + 1040 := by exact_mod_cast
      (show 24 * (N : ℝ) ≤ 52 * C.card + 5 * n + 1040 by linarith only [hcut, hmass])
    have he : 12 * (n / 12) = n := by omega
    have := holes (multiplesInInterval N 13)
    refine Or.inr ⟨h11, rfl, h13, ?_⟩
    exact final_ramp_edge (r := 12) (v := n / 12) (Or.inr rfl) (by rw [he]; exact h13)
      (by omega) (by omega) (by rw [he]; exact ha)
      (by rw [show 12 + 1 = 13 by rfl]; omega) hC hCA (by omega)

theorem final_modular_lower {s : ℝ} {n : ℕ} {A : Finset ℕ}
    (hl : 3 / 7 < s) (hu : s < 4 / 9) (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hA : A ⊆ Icc 1 ⌊s * n⌋₊) (ha : Avoids A n)
    (hc : FinalCompetitive s n A) (hshape : FinalModular s n ⌊s * n⌋₊ A) :
    A.card ≤ (finalSwitchCounts s n).1 := by
  obtain ⟨hM, hM', _⟩ := final_modular_cutoffs hl hu hn
  have hf : (⌊s * n⌋₊ : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  exact final_modular_lower_of_edge hl hu hd hn hA ha
    (final_modular_edge hd hn ha hM hM' hf hA (Subset.refl _) hc hshape)

theorem final_modular_high {s : ℝ} {n : ℕ} {A : Finset ℕ}
    (hl : 3 / 7 < s) (hu : s < 4 / 9) (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hA : A ⊆ Icc 1 ⌊(1 - s) * n⌋₊) (ha : Avoids A n)
    (hc : FinalCompetitive s n (A ∩ Icc 1 (n - ⌊(1 - s) * n⌋₊ - 1)))
    (hshape : FinalModular s n (n - ⌊(1 - s) * n⌋₊ - 1)
      (A ∩ Icc 1 (n - ⌊(1 - s) * n⌋₊ - 1))) : A.card ≤ (finalSwitchCounts s n).2 := by
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  obtain ⟨_, _, hlo, hhi, hN⟩ := final_modular_cutoffs hl hu hn
  have hf : (N : ℝ) ≤ s * n :=
    (Nat.cast_le.mpr hN).trans (Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
  exact final_modular_high_of_edge hl hu hd hn hA ha
    (final_modular_edge hd hn ha (by unfold N; omega) (by unfold N; omega) hf
      inter_subset_right inter_subset_left hc hshape)

end Erdos361.Reciprocal
