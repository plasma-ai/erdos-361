module

public import Erdos361.Exact.HalfExact

/-! # Finite margins for the interval counts below a reciprocal cutoff -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Error allowed in the dense interval sum estimate for H missing sites. -/
def outerActiveB (k H : ℕ) : ℕ := k * (k * (H + k) + 2)

/-- The two cutoffs use the same split at the deficit plus the error.
The last inequality keeps the complement of a low prefix within
the dense sum range when reflection alone does not suffice. -/
structure OuterActiveRoom (k n N u L H : ℕ) : Prop where
  hL : n - k * N + (k - 1) * k / 2 ≤ (L + 1) * (L + 2) / 2
  hfit : L + (k + 1) / 2 ≤ u
  hwide : u + k * outerActiveB k H + 4 * outerActiveB k H + L + k ≤ N
  hgap : N + 2 * (n - k * N) + 4 * outerActiveB k H ≤ 2 * u
  htop : 2 * (n - k * N) + k * H + k * (k - 1) / 2 + outerActiveB k H +
    k * (u + k * outerActiveB k H + H + k) ≤ n

/-- The prefix interval and its initial segment. -/
def outerActiveLow (k N n : ℕ) : ℕ :=
  N - n / (k + 1) + (k + 1) / 2 + triangularInverse (n - k * N + (k - 1) * k / 2 - 1)

end Erdos361.Reciprocal
