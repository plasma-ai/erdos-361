module

public import Erdos361.Exact.SevenFinite
import Erdos361.Exact.FifthSevenBounds
import Erdos361.Exact.FifthSevenLower
import Erdos361.Exact.FifthSevenUpper
import Erdos361.Exact.OuterPairs

/-! # The finite order-seven counts below one fifth -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The missing multiples control both counts. At the reflected
cutoff, complementary pairs leave a competitive prefix through N. -/
theorem fifth_seven_finite {N n : ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N ≤ n) (hn : 100000000 ≤ n)
    (hholes : ∀ A ⊆ Finset.Icc 1 N, Avoids A n → sevenCount N n ≤ A.card →
      1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n) :
    intervalMaximumSize N n = sevenCount N n + 3 ∧
      intervalMaximumSize (n - N - 1) n = n / 2 - N + sevenCount N n + 1 := by
  have hclass (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
      (hs : sevenCount N n ≤ A.card) :=
    fifth_seven_bounds h7 hl hu hA ha hs (hholes A hA ha hs)
  obtain ⟨hlo, hhi⟩ := fifth_seven_lower h60 h7 hl hu hn
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) hlo
    intro A hA ha
    by_contra! h
    exact h.not_ge (fifth_seven_upper h60 h7 hl hu hn hA ha (hclass A hA ha (by omega)))
  · refine le_antisymm (intervalMaximumSize_le ?_) hhi
    intro A hA ha
    by_contra! h
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Finset.Icc 1 N) n := fun B hB =>
      ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans Finset.inter_subset_left))
    have hc := hclass _ Finset.inter_subset_right hav (by omega)
    exact h.not_ge (fifth_seven_upper_high h60 h7 hl hu hn hA ha hc)

end Erdos361.Reciprocal
