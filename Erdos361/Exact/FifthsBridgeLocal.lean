module

public import Erdos361.Exact.FifthsBridgeCounts
import Erdos361.Exact.FifthsBridgeSeven
import Erdos361.Exact.FifthsBandWindow
import Erdos361.Exact.FinalRampRank
import Erdos361.Exact.FinalRampEdgeOrder
import Mathlib.Tactic.Linarith

/-! # Upper bounds for a prefix with one of the three shapes -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem fifths_bridge_modular {s : ℝ} {n N M l : ℕ} {A C : Finset ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n) (h11 : ¬ 11 ∣ n)
    (hs : 21 / 50 ≤ s) (hu : N < 3 * n / 7)
    (h₁ : (N : ℝ) ≤ s * n) (h₂ : s * n ≤ (N : ℝ) + 1)
    (hM : M = N ∧ l = 4 ∨ M = n - N - 1 ∧ l = 5)
    (hA : A ⊆ Icc 1 M) (ha : Avoids A n) (hC : C ⊆ Icc 1 N) (hCA : C ⊆ A)
    (hc : FifthsBridgeCompetitive s n C)
    (hh : 10 ^ 20 * (multiplesInInterval N 11 \ C).card ≤ n) :
    A.card ≤ finalRampCount 11 l M n + 3 := by
  have hlo : 21 * n ≤ 50 * (N + 1) := by
    exact_mod_cast (show 21 * (n : ℝ) ≤ 50 * ((N : ℝ) + 1) by
      linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)])
  unfold FifthsBridgeCompetitive fifthsBridgeMass at hc
  rw [ite_eq_right h11] at hc
  have hmass := (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n)).trans hc
  have hsize : 5 * N ≤ 11 * C.card + n + 220 := by exact_mod_cast
    (show 5 * (N : ℝ) ≤ 11 * C.card + n + 220 by linarith only [h₁, hmass])
  have he : 10 * (n / 10) = n := by omega
  have hholes : (multiplesInInterval N 11 \ A).card ≤ (multiplesInInterval N 11 \ C).card :=
    card_le_card (sdiff_subset_sdiff Subset.rfl hCA)
  have hedge := final_ramp_edge (N := N) (r := 10) (v := n / 10) (Or.inl rfl)
    (by rw [he]; exact h11) (by omega) (by omega) (by rw [he]; exact ha)
    (by rw [show 10 + 1 = 11 by rfl]; omega) hC hCA (by omega)
  rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact final_eleven_upper (by omega) h11 (by omega) (by omega) (by omega) (by omega) hA ha hedge

theorem fifths_bridge_local {s : ℝ} {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n) (hl : 2 * n ≤ 5 * N) (hu : N < 3 * n / 7)
    (h₁ : (N : ℝ) ≤ s * n) (h₂ : s * n ≤ (N : ℝ) + 1)
    (ha : Avoids A n)
    (hc : FifthsBridgeCompetitive s n (A ∩ Icc 1 N))
    (hh : FifthsBridgeDense s n N (10 ^ 20) (A ∩ Icc 1 N)) :
    (A ⊆ Icc 1 N → A.card ≤ fifthsBridgeLow N n) ∧
      (A ⊆ Icc 1 (n - N - 1) → A.card ≤ fifthsBridgeHigh N n) := by
  have h30 : 30 ∣ n := by omega
  have holes (B : Finset ℕ) : (B \ A).card ≤ (B \ (A ∩ Icc 1 N)).card :=
    card_le_card (sdiff_subset_sdiff Subset.rfl inter_subset_left)
  unfold fifthsBridgeLow fifthsBridgeHigh
  rcases hh with h | ⟨hs, h⟩ | ⟨h11, hs, h⟩
  · constructor
    · intro hA
      exact le_max_of_le_left (le_max_of_le_left (fifths_band_window_low h30 hn (by omega)
        (by omega) hA ha ((Nat.mul_le_mul_left _ (holes _)).trans h)).1)
    · intro hA
      have := fifths_band_window_high h30 hn (by omega) (by omega) hA ha h
      exact le_max_of_le_left (le_max_of_le_left (by omega))
  · have hlo : 59 * n ≤ 140 * (N + 1) := by
      exact_mod_cast (show 59 * (n : ℝ) ≤ 140 * ((N : ℝ) + 1) by
        linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)])
    constructor
    · intro hA
      exact le_max_of_le_left (le_max_of_le_right (fifths_bridge_seven_low hd hn
        (by omega) hu hA ha ((Nat.mul_le_mul_left _ (holes _)).trans h)))
    · intro hA
      exact le_max_of_le_left (le_max_of_le_right
        (fifths_bridge_seven_high hd hn (by omega) hu hA ha h))
  · simp only [ite_eq_right h11]
    constructor
    · intro hA
      exact le_max_of_le_right (fifths_bridge_modular hd hn h11 hs hu h₁ h₂
        (Or.inl ⟨rfl, rfl⟩) hA ha inter_subset_right inter_subset_left hc h)
    · intro hA
      exact le_max_of_le_right (fifths_bridge_modular hd hn h11 hs hu h₁ h₂
        (Or.inr ⟨rfl, rfl⟩) hA ha inter_subset_right inter_subset_left hc h)

end Erdos361.Reciprocal
