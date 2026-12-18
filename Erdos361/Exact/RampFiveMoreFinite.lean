module

public import Erdos361.Exact.RampFiveMoreReal
import Erdos361.Exact.RampFiveMoreLower
import Erdos361.Exact.RampFiveMoreUpper
import Erdos361.Exact.RampFiveUpperHigh
import Erdos361.Exact.OrderFiveDense
import Erdos361.Exact.OuterPairs

/-!
# Both finite counts for multiples of six

On targets congruent to two modulo four the first progression site
above n / 4 is three past its floor. This removes one site from
each count compared to the case of a multiple of four.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- If a large prefix misses few multiples of five, its
residue classes are forced and both finite counts are exact. -/
theorem ramp_five_more_finite {N n : ℕ} (h6 : 6 ∣ n) (h5 : ¬ 5 ∣ n)
    (hl : n / 4 + 20 ≤ N) (hN : n / 3 ≤ N) (hu : 55 * N ≤ 26 * n)
    (hholes : ∀ A ⊆ Finset.Icc 1 N, Avoids A n → rampFiveCount N n ≤ A.card →
      5000 * ((multiplesInInterval N 5 \ A).card + 10) ≤ N) :
    intervalMaximumSize N n = rampFiveMoreCount N n + 1 ∧
      intervalMaximumSize (n - N - 1) n = n / 2 - N + rampFiveMoreCount N n := by
  have hhalf : 2 * N < n := by omega
  have hclass : ∀ A ⊆ Finset.Icc 1 N, Avoids A n → rampFiveCount N n + 1 ≤ A.card →
      ∀ x ∈ A, 5 ∣ x ∨ (5 ∣ x + n ∧ n ≤ 4 * x + N ∧ N < 2 * x + 1) := by
    intro A hA ha hsize
    exact order_five_dense h5 hN hu hA ha (by unfold rampFiveCount at hsize; omega)
      (hholes A hA ha (by omega))
  by_cases h4 : 4 ∣ n
  · have h := ramp_five_finite_of_class (by omega : 12 ∣ n) h5 hl hhalf hclass
    simp only [rampFiveMoreCount, h4, ite_true]
    omega
  simp only [rampFiveMoreCount, h4, ite_false, Nat.add_zero]
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) (ramp_five_more_lower h6 h4 h5 hl hhalf)
    intro A hA ha
    by_contra! h
    have hc := hclass A hA ha (by omega)
    apply h.not_ge
    exact ramp_five_more_upper h6 h4 hl hA ha fun x hx =>
      (hc x hx).imp_right fun hv => ⟨hv.1, hv.2.1⟩
  · refine le_antisymm (intervalMaximumSize_le ?_)
      (ramp_five_more_lower_high h6 h4 h5 hl hhalf)
    intro A hA ha
    by_contra! h
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Finset.Icc 1 N) n := fun B hB =>
      ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans Finset.inter_subset_left))
    have hc := hclass _ Finset.inter_subset_right hav (by omega)
    have hv := ramp_five_upper_high_of_separated h6 hhalf hA ha fun x hx =>
      (hc x hx).imp_right fun v => ⟨v.1, by omega, v.2.2⟩
    unfold rampFiveCount at h
    omega

end Erdos361.Reciprocal
