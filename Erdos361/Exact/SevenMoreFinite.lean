module

public import Erdos361.Exact.SevenMoreDense
import Erdos361.Exact.SevenMoreUpper
import Erdos361.Exact.SevenMoreUpperHigh
import Erdos361.Exact.OuterPairs

/-!
# Finite counts on the three progressions

For both endpoints only the prefix multiples need be dense. This
condition is imposed on sets at least as large as the strict ramp.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

theorem seven_more_low_of_dense {A : Finset ℕ} {N n : ℕ}
    (h6 : 6 ∣ n) (hl : 7 * n ≤ 20 * N) (hu : 100 * (N + 1) ≤ 49 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n) (hs : sevenMoreCount N n ≤ A.card)
    (hd : 1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n) :
    ¬ 7 ∣ n ∧ A.card ≤ sevenMoreCount N n + 2 := by
  obtain ⟨h7, hclass⟩ := seven_more_dense h6 hl hu (Or.inl rfl) hA ha hA (Subset.refl _) hs hd
  exact ⟨h7, seven_more_upper h6 h7 (by omega) hl (by omega) hA ha hclass⟩

theorem seven_more_high_of_dense {A : Finset ℕ} {N n : ℕ}
    (h6 : 6 ∣ n) (hl : 7 * n ≤ 20 * N) (hu : 100 * (N + 1) ≤ 49 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hs : sevenMoreCount N n ≤ (A ∩ Icc 1 N).card)
    (hd : 1000000 * ((multiplesInInterval N 7 \ (A ∩ Icc 1 N)).card + 100) ≤ n) :
    ¬ 7 ∣ n ∧ A.card ≤ n / 2 - N + sevenMoreCount N n + 1 := by
  obtain ⟨h7, hclass⟩ := seven_more_dense h6 hl hu (Or.inr rfl) hA ha
    inter_subset_right inter_subset_left hs hd
  exact ⟨h7, seven_more_upper_high h6 h7 (by omega) (by omega) hu hA ha hclass⟩

theorem seven_more_finite {N n : ℕ} (h6 : 6 ∣ n) (h7 : ¬ 7 ∣ n)
    (hn : 60 ≤ n) (hl : 7 * n ≤ 20 * N) (hu : 100 * (N + 1) ≤ 49 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → sevenMoreCount N n ≤ A.card →
      1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n) :
    intervalMaximumSize N n = sevenMoreCount N n + 2 ∧
      intervalMaximumSize (n - N - 1) n = n / 2 - N + sevenMoreCount N n + 1 := by
  obtain ⟨hlo, hhi⟩ := seven_more_lower (N := N) h6 h7 hn (by omega) (by omega)
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) hlo
    intro A hA ha
    by_contra! h
    exact h.not_ge (seven_more_low_of_dense h6 hl hu hA ha (by omega)
      (hc A hA ha (by omega))).2
  · refine le_antisymm (intervalMaximumSize_le ?_) hhi
    intro A hA ha
    by_contra! h
    have := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hB =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
    exact h.not_ge (seven_more_high_of_dense h6 hl hu hA ha (by omega)
      (hc _ inter_subset_right hav (by omega))).2

end Erdos361.Reciprocal
