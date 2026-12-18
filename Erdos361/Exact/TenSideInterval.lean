module

public import Erdos361.Exact.HalfExact
import Erdos361.Exact.ElevenExtendLow
import Erdos361.Exact.ThirdExtendUpper
import Erdos361.Exact.ThirdWitness

/-!
# The interval counts on the approach to eleven thirty-sixths

The interval competes from 67/220 onwards. At the tie its triangular
correction wins below, while the strict rounding in the reflected
column gives the three bands one more term than the interval.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Both interval constructions are available throughout the range. -/
theorem ten_side_interval_lower {n N : ℕ} (hd : 4620 ∣ n) (hn : 1000000 ≤ n)
    (hl : 304 * n ≤ 1000 * N) (hu : 3 * N ≤ n) :
    N - n / 4 + 2 + triangularInverse (n - 3 * N + 2) ≤ intervalMaximumSize N n ∧
    n / 4 + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  exact ⟨third_interval_low_lower (by omega) hn (by omega) hu,
    third_witness (by omega) (by omega) (by omega) (by omega) hu⟩

/-- Local upper bound on the short side. -/
theorem ten_side_interval_low {n N : ℕ} {A : Finset ℕ}
    (hd : 4620 ∣ n) (hn : 1000000 ≤ n) (hl : 304 * n ≤ 1000 * N) (hu : 3 * N ≤ n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n) (hh : 100000 * (Ioc (n / 4) N \ A).card ≤ n) :
    A.card ≤ N - n / 4 + 2 + triangularInverse (n - 3 * N + 2) :=
  third_interval_low_upper (by omega) hn (by omega) hu hA ha hh

/-- The reflected count needs only the density of the short prefix. -/
theorem ten_side_interval_high {n N : ℕ} {A : Finset ℕ}
    (hd : 4620 ∣ n) (hn : 1000000 ≤ n) (hl : 304 * n ≤ 1000 * N) (hu : 3 * N ≤ n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 100000 * (Ioc (n / 4) N \ A).card ≤ n) : A.card ≤ n / 4 + 1 :=
  third_interval_upper (by omega) hn (by omega) (by omega) (by omega) hu hA ha

/-- At 67/220 the reflected prefix stops one site earlier. -/
theorem ten_side_interval_tie {n : ℕ} (hd : 4620 ∣ n) (hn : 1000000 ≤ n) :
    let N := 67 * n / 220
    3 * n / 55 + 5 ≤ N - n / 4 + 2 + triangularInverse (n - 3 * N + 2) ∧
    n / 2 - (N - 1) + 3 * n / 55 + 1 = n / 4 + 2 := by
  let z := n - 3 * (67 * n / 220) + 2
  have hL : 3 ≤ triangularInverse z := by
    by_contra! h
    have ht := (triangularInverse_spec z).2
    have := Nat.mul_le_mul (show triangularInverse z + 1 ≤ 3 by omega)
      (show triangularInverse z + 2 ≤ 4 by omega)
    unfold z at *
    omega
  unfold z at hL
  dsimp
  omega

end Erdos361.Reciprocal
