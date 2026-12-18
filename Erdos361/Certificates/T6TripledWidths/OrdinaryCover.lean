module

public import Erdos361.Certificates.T6TripledWidths.OrdinaryData
public import Erdos361.Certificates.T6Order50.Bound
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Applying the ordinary direct-cap table -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- A listed ordinary core has score below the benchmark from its physical individual caps. -/
theorem ordinary_score_lt_of_mem {c : OrdinaryCore} (hc : c ∈ ordinaryCores) {m : ℕ → ℝ}
    (hm : ∀ r < c.key.order, m r ≤ (c.cap r : ℝ)) :
    (∑ r ∈ Finset.range c.key.order, m r) / c.denominator / c.key.order < 3 / 56 :=
  ordinary_sound (List.all_eq_true.mp ordinaryCores_ok c hc) hm

end Erdos361.Certificates.T6TripledWidths
