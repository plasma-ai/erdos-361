module

public import Erdos361.Exact.FinalControl
public import Erdos361.Exact.FinalRampRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Comparing the two modular shapes with the switch counts

At the two tied densities the strict ramp comparisons use the
exact rational cutoffs. Elsewhere the order-eleven bound applies
directly to the rounded cutoff.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The final two alternatives in the prefix classification. -/
def FinalModular (s : ℝ) (n N : ℕ) (C : Finset ℕ) : Prop :=
  (¬ 11 ∣ n ∧ 61 / 140 ≤ s ∧ 10 ^ 20 * (multiplesInInterval N 11 \ C).card ≤ n) ∨
  (11 ∣ n ∧ s = 37 / 84 ∧ ¬ 13 ∣ n ∧ 10 ^ 20 * (multiplesInInterval N 13 \ C).card ≤ n)

/-- The edge bounds constrain the whole set, including terms above the prefix. -/
def FinalModularEdge (s : ℝ) (n : ℕ) (A : Finset ℕ) : Prop :=
  (¬ 11 ∣ n ∧ 61 / 140 ≤ s ∧ ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * (n / 10) [MOD 11] →
    j * (n / 10) ≤ y + (n / 10) / 1000) ∨
  (11 ∣ n ∧ s = 37 / 84 ∧ ¬ 13 ∣ n ∧ ∀ y ∈ A, ∀ j : ℕ, j ≤ 12 →
    y ≡ j * (n / 12) [MOD 13] → j * (n / 12) ≤ y + (n / 12) / 1000)

theorem final_modular_cutoffs {s : ℝ} {n : ℕ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (hn : 10 ^ 20 ≤ n) :
    let M := ⌊s * n⌋₊
    let H := ⌊(1 - s) * n⌋₊
    3 * n < 7 * (M + 1) ∧ 9 * M < 4 * n ∧ 5 * n < 9 * (H + 1) ∧
      7 * H < 4 * n ∧ n - H - 1 ≤ M := by
  let M := ⌊s * n⌋₊
  let H := ⌊(1 - s) * n⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₁ := mul_lt_mul_of_pos_right hl hn'
  have h₂ := mul_lt_mul_of_pos_right hu hn'
  have hM : (M : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
  have hM' : s * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hH : (H : ℝ) ≤ (1 - s) * n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
  have hH' : (1 - s) * n < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsum : n < M + H + 1 + 1 := by exact_mod_cast
    (show (n : ℝ) < (M : ℝ) + H + 1 + 1 by linarith)
  refine ⟨?_, ?_, ?_, ?_, show n - H - 1 ≤ M by omega⟩
  · exact_mod_cast (show 3 * (n : ℝ) < 7 * ((M : ℝ) + 1) by linarith)
  · exact_mod_cast (show 9 * (M : ℝ) < 4 * n by linarith)
  · exact_mod_cast (show 5 * (n : ℝ) < 9 * ((H : ℝ) + 1) by linarith)
  · exact_mod_cast (show 7 * (H : ℝ) < 4 * n by linarith)

private theorem final_modular_floor (a b n : ℕ) :
    ⌊(a : ℝ) / b * n⌋₊ = a * n / b := by
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div]

theorem final_modular_lower_of_edge {s : ℝ} {n : ℕ} {A : Finset ℕ}
    (hl : 3 / 7 < s) (hu : s < 4 / 9) (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hA : A ⊆ Icc 1 ⌊s * n⌋₊) (ha : Avoids A n) (he : FinalModularEdge s n A) :
    A.card ≤ (finalSwitchCounts s n).1 := by
  obtain ⟨hM, hM', _⟩ := final_modular_cutoffs hl hu hn
  unfold finalSwitchCounts
  dsimp only
  rcases he with ⟨h11, hs, hedge⟩ | ⟨h11, rfl, h13, hedge⟩
  · have h := final_eleven_upper (l := 4) (by omega) h11 (by omega) (Or.inl rfl)
      (by omega) (by omega) hA ha hedge
    rw [ite_eq_right h11]
    rcases hs.eq_or_lt with rfl | hlt
    · rw [ite_eq_left le_rfl]
      have hf : ⌊(61 : ℝ) / 140 * n⌋₊ = 61 * n / 140 := by
        simpa using final_modular_floor 61 140 n
      rw [hf] at h
      exact h.trans (final_eleven_compare hd h11).1.le
    · rw [ite_eq_right (not_le.mpr hlt)]
      exact h
  · have h := final_thirteen_upper (l := 5) (by omega) h13 (by omega) (Or.inl rfl)
      (by omega) (by omega) hA ha hedge
    have hf : ⌊(37 : ℝ) / 84 * n⌋₊ = 37 * n / 84 := by
      simpa using final_modular_floor 37 84 n
    rw [ite_eq_left h11, ite_eq_right (lt_irrefl _), ite_eq_left rfl, hf]
    rw [hf] at h
    exact h.trans (final_thirteen_compare (by omega) h13).1.le

theorem final_modular_high_of_edge {s : ℝ} {n : ℕ} {A : Finset ℕ}
    (hl : 3 / 7 < s) (hu : s < 4 / 9) (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hA : A ⊆ Icc 1 ⌊(1 - s) * n⌋₊) (ha : Avoids A n) (he : FinalModularEdge s n A) :
    A.card ≤ (finalSwitchCounts s n).2 := by
  obtain ⟨_, _, hH, hH', _⟩ := final_modular_cutoffs hl hu hn
  unfold finalSwitchCounts
  dsimp only
  rcases he with ⟨h11, hs, hedge⟩ | ⟨h11, rfl, h13, hedge⟩
  · have h := final_eleven_upper (l := 5) (by omega) h11 (by omega) (Or.inr rfl)
      (by omega) (by omega) hA ha hedge
    rw [ite_eq_right h11]
    rcases hs.eq_or_lt with rfl | hlt
    · have hf : ⌊(1 - (61 : ℝ) / 140) * n⌋₊ = 79 * n / 140 := by
        rw [show (1 : ℝ) - 61 / 140 = 79 / 140 by norm_num]
        simpa using final_modular_floor 79 140 n
      rw [ite_eq_left le_rfl, hf, show n - 79 * n / 140 - 1 = 61 * n / 140 - 1 by omega]
      rw [hf] at h
      exact h.trans (final_eleven_compare hd h11).2.le
    · rw [ite_eq_right (not_le.mpr hlt)]
      exact h
  · have h := final_thirteen_upper (l := 6) (by omega) h13 (by omega) (Or.inr rfl)
      (by omega) (by omega) hA ha hedge
    have hf : ⌊(1 - (37 : ℝ) / 84) * n⌋₊ = 47 * n / 84 := by
      rw [show (1 : ℝ) - 37 / 84 = 47 / 84 by norm_num]
      simpa using final_modular_floor 47 84 n
    rw [ite_eq_left h11, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    rw [hf] at h
    exact h.trans (final_thirteen_compare (by omega) h13).2.le

end Erdos361.Reciprocal
