module

public import Erdos361.Exact.ElevenSideExactBounds
public import Erdos361.Exact.ElevenSideTransferStable
import Erdos361.Exact.ElevenSideLower
import Erdos361.Exact.ElevenSideUpper
import Erdos361.Exact.ElevenExtendLow
import Erdos361.Exact.ThirdExtendUpper
import Erdos361.Exact.ThirdWitness
import Erdos361.Exact.OuterPairs
import Erdos361.Exact.CriticalMultiples
import Erdos361.Reciprocal.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Applying both finite bounds on either side of three tenths -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem eleven_side_high_dense {s : ℝ} {j k N n : ℕ} {A : Finset ℕ}
    (hc : ∀ B ⊆ Icc 1 N, Avoids B n → ElevenSideNeed s j k N n B → ElevenSideDense s N n B)
    (ha : Avoids A n) (hsize : ElevenSideNeed s j k N n (A ∩ Icc 1 N)) :
    ElevenSideDense s N n A := by
  have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
  have hsub (T : Finset ℕ) : (T \ A).card ≤ (T \ (A ∩ Icc 1 N)).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left)
  rcases hc _ inter_subset_right hav hsize with ⟨he, h⟩ | h
  · exact Or.inl ⟨he, (Nat.mul_le_mul_left _ (hsub _)).trans h⟩
  · right
    have := hsub (multiplesInInterval N 11)
    dsimp only at h ⊢
    split at h <;> simp only [*, ↓reduceIte] <;> omega

theorem eleven_side_finite_left {s : ℝ} {n N : ℕ} (hs : s < 3 / 10)
    (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n) (hn : 1000000 ≤ n)
    (hl : 295 * n ≤ 1000 * N) (hu : 10 * N < 3 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → ElevenSideNeed s 3 3 N n A → ElevenSideDense s N n A) :
    intervalMaximumSize N n = finalRampCount 11 2 N n + 4 ∧
      intervalMaximumSize (n - N - 1) n = finalRampCount 11 7 (n - N - 1) n + 4 := by
  obtain ⟨v, rfl⟩ := (show 10 ∣ n by omega)
  have hv : 10 * v / 10 = v := by omega
  have hne : s ≠ 43 / 140 := by linarith
  constructor
  · have hM : 2 * (10 * v / 10) ≤ N := by omega
    have hw := eleven_side_lower hd h11 (by omega) (by decide) hM
    refine le_antisymm ?_ hw
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider N (10 * v) (by omega)
    have hr := (eleven_side_rounding (k := 3) hM (by decide)).2
    have hh := hc A hA ha (Or.inl (by omega))
    simp only [ElevenSideDense, hne, false_and, false_or, ite_eq_left hs, hv] at hh
    rw [← he]
    exact eleven_side_upper_two h11 (by omega) (by omega) hA ha hh
  · have hM : 7 * (10 * v / 10) ≤ 10 * v - N - 1 := by omega
    have hw := eleven_side_lower hd h11 (by omega) (by decide) hM
    refine le_antisymm ?_ hw
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider (10 * v - N - 1) (10 * v)
      (by omega)
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hr := (eleven_side_rounding (k := 28) hM (by decide)).2
    have hh := eleven_side_high_dense hc ha (Or.inl (by omega))
    simp only [ElevenSideDense, hne, false_and, false_or, ite_eq_left hs, hv] at hh
    rw [← he]
    exact eleven_side_upper_seven h11 (by omega) (by omega) hA ha hh

theorem eleven_side_finite_right {s : ℝ} {n N : ℕ} (hs : 3 / 10 < s) (hs' : s < 43 / 140)
    (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n) (hn : 1000000 ≤ n)
    (hl : 3 * n < 10 * N) (hu : 1000 * N ≤ 308 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → ElevenSideNeed s 4 6 N n A → ElevenSideDense s N n A) :
    intervalMaximumSize N n = finalRampCount 11 3 N n + 3 ∧
      intervalMaximumSize (n - N - 1) n = finalRampCount 11 6 (n - N - 1) n + 4 := by
  obtain ⟨v, rfl⟩ := (show 10 ∣ n by omega)
  have hv : 10 * v / 10 = v := by omega
  constructor
  · have hM : 3 * (10 * v / 10) ≤ N := by omega
    have hw := eleven_side_lower hd h11 (by omega) (by decide) hM
    refine le_antisymm ?_ hw
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider N (10 * v) (by omega)
    have hr := (eleven_side_rounding (k := 6) hM (by decide)).2
    have hh := hc A hA ha (Or.inl (by omega))
    simp only [ElevenSideDense, hs'.ne, false_and, false_or, ite_eq_right hs.not_gt, hv] at hh
    rw [← he]
    exact eleven_side_upper_three h11 (by omega) (by omega) hA ha hh
  · have hM : 6 * (10 * v / 10) ≤ 10 * v - N - 1 := by omega
    have hw := eleven_side_lower hd h11 (by omega) (by decide) hM
    refine le_antisymm ?_ hw
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider (10 * v - N - 1) (10 * v)
      (by omega)
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hr := (eleven_side_rounding (k := 21) hM (by decide)).2
    have hh := eleven_side_high_dense hc ha (Or.inl (by omega))
    simp only [ElevenSideDense, hs'.ne, false_and, false_or, ite_eq_right hs.not_gt, hv] at hh
    rw [← he]
    exact eleven_side_upper_six h11 (by omega) (by omega) hA ha hh

private theorem eleven_side_nondividing {n N : ℕ} {A : Finset ℕ} (hn : 1000000 ≤ n)
    (hl : 305 * n ≤ 1000 * N) (hu : 1000 * N ≤ 308 * n) (ha : Avoids A n)
    (hh : 10 ^ 12 * ((multiplesInInterval N 11 \ A).card + 1) + 3 * (n / 10) ≤ N) :
    ¬ 11 ∣ n := by
  intro h11
  exact forbid_deficit_of_multiples (k := 4) (q := 11) (N := N) (by decide) ha
    (empty_subset _) (by simpa) (by simp; omega) (by omega) (by simp)

/-- At the transition compare the two constructions in each column.
When eleven divides the target, only the interval is possible. -/
theorem eleven_side_finite_join {n N : ℕ} (hd : 420 ∣ n) (hn : 1000000 ≤ n)
    (hl : 305 * n ≤ 1000 * N) (hu : 1000 * N ≤ 308 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → ElevenSideNeed (43 / 140) 4 6 N n A →
      ElevenSideDense (43 / 140) N n A) :
    let low := N - n / 4 + 2 + triangularInverse (n - 3 * N + 2)
    let high := n / 4 + 1
    intervalMaximumSize N n = (if 11 ∣ n then low else max (finalRampCount 11 3 N n + 3) low) ∧
    intervalMaximumSize (n - N - 1) n =
      (if 11 ∣ n then high else max (finalRampCount 11 6 (n - N - 1) n + 4) high) := by
  obtain ⟨v, rfl⟩ := (show 10 ∣ n by omega)
  have hv : 10 * v / 10 = v := by omega
  have hs : ¬ (43 : ℝ) / 140 < 3 / 10 := by norm_num
  have h6 : 6 ∣ 10 * v := by omega
  have hN : N = 10 * v - (10 * v - N - 1) - 1 := by omega
  dsimp only
  constructor
  · have hw := eleven_extend_low_lower (by omega) hn hl (by omega)
    have hr (h11 : ¬ 11 ∣ 10 * v) :
        finalRampCount 11 3 N (10 * v) + 3 ≤ intervalMaximumSize N (10 * v) :=
      eleven_side_lower hd h11 (by omega) (l := 3) (by decide) (by omega)
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider N (10 * v) (by omega)
    rcases hc A hA ha (Or.inr ⟨rfl, by omega⟩) with ⟨_, hi⟩ | hh
    · have := eleven_extend_low_upper (by omega) hn hl (by omega) hA ha hi
      split
      · omega
      · rename_i h11
        have := hr h11
        omega
    · simp only [ite_eq_right hs] at hh
      have h11 := eleven_side_nondividing hn hl hu ha hh
      have := hr h11
      rw [hv] at hh
      have := eleven_side_upper_three h11 (by omega) (by omega) hA ha hh
      rw [ite_eq_right h11]
      omega
  · have hw := third_witness h6 hN (by omega) (by omega) (by omega)
    have hr (h11 : ¬ 11 ∣ 10 * v) :
        finalRampCount 11 6 (10 * v - N - 1) (10 * v) + 4 ≤
          intervalMaximumSize (10 * v - N - 1) (10 * v) :=
      eleven_side_lower hd h11 (by omega) (l := 6) (by decide) (by omega)
    obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider (10 * v - N - 1) (10 * v)
      (by omega)
    have hp := outer_pairs (N := N) (by omega) hA ha
    rcases eleven_side_high_dense hc ha (Or.inr ⟨rfl, by omega⟩) with ⟨_, hi⟩ | hh
    · have := eleven_extend_upper h6 hn hN (by omega) hl (by omega) hA ha hi
      split
      · omega
      · rename_i h11
        have := hr h11
        omega
    · simp only [ite_eq_right hs] at hh
      have h11 := eleven_side_nondividing hn hl hu ha hh
      have := hr h11
      rw [hv] at hh
      have := eleven_side_upper_six h11 (by omega) (by omega) hA ha hh
      rw [ite_eq_right h11]
      omega

end Erdos361.Reciprocal
