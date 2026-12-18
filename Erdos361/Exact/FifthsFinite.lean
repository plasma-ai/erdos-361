module

public import Erdos361.Exact.FifthsControl
import Erdos361.Exact.FifthsBand
import Erdos361.Exact.SevenMoreFinite
import Erdos361.Exact.OuterPairs

/-!
# Counting the three shapes at two and three fifths

Order seven falls short at both cutoffs. In the reflected count
the prefix is one site shorter and loses a full term of the second
progression. Order four can tie only at the lower cutoff.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem fifths_seven {n : ℕ} (hd : 30 ∣ n) (hn : 10 ^ 20 ≤ n) (h7 : ¬ 7 ∣ n) :
    sevenMoreCount (2 * n / 5) n < n / 10 ∧
      sevenMoreCount (2 * n / 5 - 1) n + 1 < n / 10 := by
  have hm : ¬ 7 ∣ 2 * n / 5 - n / 3 := by
    rintro ⟨k, hk⟩
    exact h7 ⟨15 * k, by omega⟩
  have hu : 7 ∣ 2 * n / 5 - n / 6 := ⟨n / 30, by omega⟩
  unfold sevenMoreCount
  omega

theorem fifths_competitive_low {n K : ℕ} {A : Finset ℕ}
    (hd : 30 ∣ n) (hn : 10 ^ 20 ≤ n) (hK : 10 ^ 20 ≤ K)
    (hA : A ⊆ Icc 1 (2 * n / 5)) (ha : Avoids A n) (hs : n / 10 + 2 ≤ A.card)
    (hc : ∀ B ⊆ Icc 1 (2 * n / 5), Avoids B n → n / 10 ≤ B.card →
      FifthsDense n (2 * n / 5) K B) :
    A.card = n / 10 + 2 ∧
      (K * (Ioc (n / 6) (n / 5) \ A).card ≤ n ∨ (¬ 4 ∣ n ∧ FourDense (2 * n / 5) n A)) := by
  rcases hc A hA ha (by omega) with hb | ⟨h4, hf⟩ | hg
  · have h := fifths_band_low hd hn hA ha ((Nat.mul_le_mul_right _ hK).trans hb)
    exact ⟨h.antisymm hs, Or.inl hb⟩
  · have := four_upper (by omega) h4 (by omega) (by omega) hA ha hf
    exact ⟨by omega, Or.inr ⟨h4, hf⟩⟩
  · have hcount : sevenMoreCount (2 * n / 5) n ≤ A.card := by unfold sevenMoreCount; omega
    obtain ⟨h7, hu⟩ := seven_more_low_of_dense (by omega) (by omega) (by omega) hA ha hcount hg
    have := (fifths_seven hd hn h7).1
    omega

theorem fifths_competitive_high {n K : ℕ} {A : Finset ℕ}
    (hd : 30 ∣ n) (hn : 10 ^ 20 ≤ n) (hK : 10 ^ 20 ≤ K)
    (hA : A ⊆ Icc 1 (3 * n / 5)) (ha : Avoids A n) (hs : n / 5 + 1 ≤ A.card)
    (hc : ∀ B ⊆ Icc 1 (2 * n / 5 - 1), Avoids B n → n / 10 ≤ B.card →
      FifthsDense n (2 * n / 5 - 1) K B) :
    A.card = n / 5 + 1 ∧ K * (Ioc (n / 6) (n / 5) \ (A ∩ Icc 1 (2 * n / 5 - 1))).card ≤ n := by
  have hsub : A ⊆ Icc 1 (n - (2 * n / 5 - 1) - 1) := by
    rwa [show n - (2 * n / 5 - 1) - 1 = 3 * n / 5 by omega]
  have := outer_pairs (by omega) hsub ha
  have hav : Avoids (A ∩ Icc 1 (2 * n / 5 - 1)) n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  rcases hc _ inter_subset_right hav (by omega) with hb | ⟨h4, hf⟩ | hg
  · have h := fifths_band_high hd hn hA ha ((Nat.mul_le_mul_right _ hK).trans hb)
    exact ⟨h.antisymm hs, hb⟩
  · have := four_upper_high (by omega) h4 (by omega) (by omega) hsub ha hf
    omega
  · have hcount : sevenMoreCount (2 * n / 5 - 1) n ≤ (A ∩ Icc 1 (2 * n / 5 - 1)).card := by
      unfold sevenMoreCount
      omega
    obtain ⟨h7, hu⟩ := seven_more_high_of_dense (by omega) (by omega) (by omega) hsub ha hcount hg
    have := (fifths_seven hd hn h7).2
    omega

theorem fifths_upper {n : ℕ} (hd : 30 ∣ n) (hn : 10 ^ 20 ≤ n)
    (h₁ : ∀ A ⊆ Icc 1 (2 * n / 5), Avoids A n → n / 10 ≤ A.card →
      FifthsDense n (2 * n / 5) (10 ^ 20) A)
    (h₂ : ∀ A ⊆ Icc 1 (2 * n / 5 - 1), Avoids A n → n / 10 ≤ A.card →
      FifthsDense n (2 * n / 5 - 1) (10 ^ 20) A) :
    intervalMaximumSize (2 * n / 5) n ≤ n / 10 + 2 ∧
      intervalMaximumSize (3 * n / 5) n ≤ n / 5 + 1 := by
  constructor
  · apply intervalMaximumSize_le
    intro A hA ha
    by_contra! h
    exact h.ne' (fifths_competitive_low hd hn le_rfl hA ha h.le h₁).1
  · apply intervalMaximumSize_le
    intro A hA ha
    by_contra! h
    exact h.ne' (fifths_competitive_high hd hn le_rfl hA ha h.le h₂).1

end Erdos361.Reciprocal
