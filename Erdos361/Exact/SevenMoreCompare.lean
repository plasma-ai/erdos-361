module

public import Erdos361.Exact.SevenMore
public import Erdos361.Exact.HalfExact

/-!
# Comparing the integer counts at 11/24 and 13/24

In the lower comparison the gap differs from the triangular
correction by at most one. The reflected counts may tie.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Both the floor and the ceiling minus one give the interval
an advantage of at most two before the additive corrections. -/
theorem seven_more_rounding {n N : ℕ} (h6 : 6 ∣ n) (hn : 60 ≤ n)
    (hl : 11 * n ≤ 24 * (N + 1)) (hu : 24 * N ≤ 11 * n) :
    sevenMoreCount N n ≤ N - n / 3 ∧ N - n / 3 ≤ sevenMoreCount N n + 2 := by
  unfold sevenMoreCount
  omega

theorem seven_more_compare {n N : ℕ} (h6 : 6 ∣ n) (hn : 60 ≤ n)
    (hl : 11 * n ≤ 24 * (N + 1)) (hu : 24 * N ≤ 11 * n) :
    sevenMoreCount N n + 2 < N - n / 3 + 1 + triangularInverse (n - 2 * N) ∧
      n / 2 - N + sevenMoreCount N n + 1 ≤ n / 6 + 1 := by
  have h := (seven_more_rounding h6 hn hl hu).1
  have hL : 2 ≤ triangularInverse (n - 2 * N) := by
    have := (triangularInverse_spec (n - 2 * N)).2
    by_contra! h
    have := Nat.mul_le_mul (show triangularInverse (n - 2 * N) + 1 ≤ 2 by omega)
      (show triangularInverse (n - 2 * N) + 2 ≤ 3 by omega)
    omega
  omega

end Erdos361.Reciprocal
