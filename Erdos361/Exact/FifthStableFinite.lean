module

public import Erdos361.Exact.Fifth
import Erdos361.Exact.OuterPairs

/-!
# Reducing both fifth-band comparisons to the short prefix

The two interval witnesses and the available progressions modulo
eleven and thirteen give the same four prefix requirements at
both cutoffs. On the reflected side the upper pairs account for
at most n/2 - N additional terms.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Lower bounds for the size of a competitive short prefix. -/
def FifthCompetitive (k N n : ℕ) : Prop :=
  n / 42 ≤ k ∧ N - n / 6 ≤ k ∧ (¬ 11 ∣ n → fifthEleven N n ≤ k) ∧
    (¬ 13 ∣ n → fifthThirteen N n ≤ k)

private theorem fifth_shape_of_prefix {A : Finset ℕ} {N n J : ℕ} (hl : n / 6 ≤ N)
    (h : FifthShape (A ∩ Icc 1 N) N n J) : FifthShape A N n J := by
  have hle (X : Finset ℕ) : (X \ A).card ≤ (X \ (A ∩ Icc 1 N)).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left)
  rcases h with hs | ⟨hp, g, hg, hg', h0, h1⟩ | ⟨hj, hp, hh, u, hu, hc⟩
  · apply Or.inl
    rcases hs with ⟨hj, hh, he⟩ | hh | ⟨hp, hh⟩ | ⟨hp, hh⟩
    · rw [inter_assoc, inter_eq_right.mpr (Icc_subset_Icc_right hl)] at he
      exact Or.inl ⟨hj, (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hle _))).trans hh, he⟩
    · exact Or.inr (Or.inl ((Nat.mul_le_mul_left _ (Nat.succ_le_succ (hle _))).trans hh))
    · exact Or.inr (Or.inr (Or.inl
        ⟨hp, (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hle _))).trans hh⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨hp, (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hle _))).trans hh⟩))
  · refine Or.inr (Or.inl ⟨hp, g, hg, hg', ?_, ?_⟩)
    · exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hle _) 100)).trans h0
    · exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hle _) 100)).trans h1
  · refine Or.inr (Or.inr ⟨hj, hp, ?_, u, hu, ?_⟩)
    · exact (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hle _))).trans hh
    · exact hc.trans (card_le_card (filter_subset_filter _ inter_subset_left))

theorem fifth_low_prefix {N n : ℕ} (_hd : 420 ∣ n) (_hn : 100000000 ≤ n)
    (_hl : n / 6 + 1000 ≤ N) (_hu : 5 * N + 1000 ≤ n)
    (h : ∀ A ⊆ Icc 1 N, Avoids A n → FifthCompetitive A.card N n →
      FifthShape A N n (8 * (n / 42))) : FifthLowControl N n := by
  intro A hA ha hs
  apply h A hA ha
  simp only [fifthLow, max_le_iff] at hs
  obtain ⟨⟨hi, hp⟩, _, h11, h13⟩ := hs
  refine ⟨by omega, by omega, fun hd => ?_, fun hd => ?_⟩
  · rw [ite_eq_right hd] at h11
    omega
  · rw [ite_eq_right hd] at h13
    omega

theorem fifth_high_prefix {N n : ℕ} (_hd : 420 ∣ n) (_hn : 100000000 ≤ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n)
    (h : ∀ A ⊆ Icc 1 N, Avoids A n → FifthCompetitive A.card N n →
      FifthShape A N n (8 * (n / 42) - 1)) : FifthHighControl N n := by
  intro A hA ha hs
  have hpair := outer_pairs (N := N) (by omega) hA ha
  have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
  apply fifth_shape_of_prefix (by omega)
  apply h _ inter_subset_right hav
  simp only [fifthHigh, max_le_iff] at hs
  obtain ⟨⟨hi, hp⟩, _, h11, h13⟩ := hs
  refine ⟨by omega, by omega, fun hd => ?_, fun hd => ?_⟩
  · rw [ite_eq_right hd] at h11
    omega
  · rw [ite_eq_right hd] at h13
    omega

end Erdos361.Reciprocal
