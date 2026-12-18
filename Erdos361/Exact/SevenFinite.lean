module

public import Erdos361.Exact.SevenBounds
import Erdos361.Exact.SevenLower
import Erdos361.Exact.SevenLowerHigh
import Erdos361.Exact.SevenUpper
import Erdos361.Exact.SevenUpperHigh
import Erdos361.Exact.OuterPairs

/-!
# Finite counts on the order-seven ramp

The prefix and its reflection both reduce to counting missing
multiples in competitive prefixes. In the reflected direction the
pair bound guarantees a competitive prefix through N.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The number of multiples and strict label-one sites. -/
def sevenCount (N n : ℕ) : ℕ :=
  N / 7 + ((N + n) / 7 - n / 6)

/-- A bound on the missing multiples of seven suffices for both counts. -/
theorem third_join_seven_finite {N n : ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (hhi : 100 * N ≤ 32 * n) (hn : 100000 ≤ n)
    (hholes : ∀ A ⊆ Finset.Icc 1 N, Avoids A n → sevenCount N n ≤ A.card →
      1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n) :
    intervalMaximumSize N n = sevenCount N n + 3 ∧
      intervalMaximumSize (n - N - 1) n = n / 2 - N + sevenCount N n + 1 := by
  have hclass (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
      (hs : sevenCount N n ≤ A.card) :=
    third_join_seven_bounds h7 hlo hhi hA ha hs (hholes A hA ha hs)
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) (third_join_seven_lower h60 h7 hlo hhi hn)
    intro A hA ha
    by_contra! h
    exact h.not_ge (third_join_seven_upper h60 h7 hlo hhi hn hA ha (hclass A hA ha (by omega)))
  · refine le_antisymm (intervalMaximumSize_le ?_) (third_join_seven_lower_high h60 h7 hlo hhi hn)
    intro A hA ha
    by_contra! h
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Finset.Icc 1 N) n := fun B hB =>
      ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans Finset.inter_subset_left))
    have hc := hclass _ Finset.inter_subset_right hav (by omega)
    exact h.not_ge (third_join_seven_upper_high h60 h7 hlo hhi hn hA ha hc)

/-- Restrict both counts to the window about three tenths. -/
theorem seven_finite {N n : ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hlo : 20 * n ≤ 100 * N) (hhi : 100 * N ≤ 31 * n) (hn : 100000 ≤ n)
    (hholes : ∀ A ⊆ Finset.Icc 1 N, Avoids A n → sevenCount N n ≤ A.card →
      1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n) :
    intervalMaximumSize N n = sevenCount N n + 3 ∧
      intervalMaximumSize (n - N - 1) n = n / 2 - N + sevenCount N n + 1 := by
  exact third_join_seven_finite h60 h7 hlo (by omega) hn hholes

end Erdos361.Reciprocal
