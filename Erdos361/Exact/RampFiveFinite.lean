module

public import Erdos361.Exact.RampFiveBounds
import Erdos361.Exact.RampFiveLowerHigh
import Erdos361.Exact.RampFiveUpperHigh
import Erdos361.Exact.OuterPairs

/-!
# Exact finite counts for the ramp modulo five

A single bound on missing multiples in competitive prefixes proves both
values. The reflected count includes one site per complementary pair
but allows one fewer exceptional term.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Count the strict model through the integer endpoint N. -/
def rampFiveCount (N n : ℕ) : ℕ :=
  N / 5 + ((N + n) / 5 - n / 4)

/-- A class bound on each competitive prefix controls both cutoffs.
The separation condition ensures that summing two nonmultiples
leaves the prefix. -/
theorem ramp_five_finite_of_class {N n : ℕ} (h12 : 12 ∣ n) (h5 : ¬ 5 ∣ n)
    (hl : n / 4 + 20 ≤ N) (hu : 2 * N < n)
    (hclass : ∀ A ⊆ Finset.Icc 1 N, Avoids A n → rampFiveCount N n + 1 ≤ A.card →
      ∀ x ∈ A, 5 ∣ x ∨ (5 ∣ x + n ∧ n ≤ 4 * x + N ∧ N < 2 * x + 1)) :
    intervalMaximumSize N n = rampFiveCount N n + 2 ∧
      intervalMaximumSize (n - N - 1) n = n / 2 - N + rampFiveCount N n + 1 := by
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) (ramp_five_lower_of_half h12 h5 hl hu)
    intro A hA ha
    by_contra! h
    have hc := hclass A hA ha (by omega)
    apply h.not_ge
    exact ramp_five_upper h12 hl hA ha fun x hx =>
      (hc x hx).imp_right fun hv => ⟨hv.1, by omega⟩
  · refine le_antisymm (intervalMaximumSize_le ?_) (ramp_five_lower_high_of_half h12 h5 hl hu)
    intro A hA ha
    by_contra! h
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Finset.Icc 1 N) n := fun B hB =>
      ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans Finset.inter_subset_left))
    have hc := hclass _ Finset.inter_subset_right hav (by omega)
    have hv := ramp_five_upper_high_of_separated (by omega : 6 ∣ n) hu hA ha fun x hx =>
      (hc x hx).imp_right fun h => ⟨h.1, by omega, h.2.2⟩
    rw [show (n + 3) / 4 = n / 4 by omega] at hv
    exact h.not_ge hv

/-- At either cutoff it suffices to control missing multiples in the
short prefix. No separate hypothesis on the other classes is needed. -/
theorem ramp_five_finite {N n : ℕ} (h12 : 12 ∣ n) (h5 : ¬ 5 ∣ n)
    (hl : n / 4 + 20 ≤ N) (hu : 3 * N < n)
    (hholes : ∀ A ⊆ Finset.Icc 1 N, Avoids A n → rampFiveCount N n ≤ A.card →
      5000 * ((multiplesInInterval N 5 \ A).card + 10) ≤ min N (n - 3 * N)) :
    intervalMaximumSize N n = rampFiveCount N n + 2 ∧
      intervalMaximumSize (n - N - 1) n = n / 2 - N + rampFiveCount N n + 1 := by
  apply ramp_five_finite_of_class h12 h5 hl (by omega)
  intro A hA ha hs x hx
  have hc := ramp_five_bounds h5 hl hA ha hs (hholes A hA ha (by omega))
  exact (hc x hx).imp_right fun h => ⟨h.1, by omega, by omega⟩

end Erdos361.Reciprocal
