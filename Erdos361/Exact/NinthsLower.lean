module

public import Erdos361.Exact.HalfExact
import all Erdos361.Exact.FinalSwitchLower

/-! # Interval lower bounds on both sides of four ninths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The low interval admits an initial segment. Its reflection
already reaches the midpoint and needs only the interval. -/
theorem ninths_lower {n N : ℕ} (hd : 210 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hl : 31 * n / 70 ≤ N) (hu : 2 * N < n) :
    N - n / 3 + 1 + triangularInverse (n - 2 * N) ≤ intervalMaximumSize N n ∧
      n / 6 + 1 ≤ intervalMaximumSize (n - N - 1) n :=
  ⟨final_interval_lower hd (by omega) (by omega) (by omega),
    half_interval_lower_of_ge_half (by omega) (by omega) (by omega)⟩

end Erdos361.Reciprocal
