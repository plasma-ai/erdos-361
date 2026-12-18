module

public import Erdos361.Exact.FifthsBandWindow

/-!
# The two-band upper bounds at two and three fifths

At the reflected endpoint the strict prefix ends one site below
two fifths.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The first band alone suffices to locate the two-band case. -/
theorem fifths_band_low {n : ℕ} {A : Finset ℕ}
    (hd : 30 ∣ n) (hn : 10 ^ 20 ≤ n) (hA : A ⊆ Icc 1 (2 * n / 5)) (ha : Avoids A n)
    (hh : 10 ^ 20 * (Ioc (n / 6) (n / 5) \ A).card ≤ n) :
    A.card ≤ n / 10 + 2 :=
  (fifths_band_window_low hd hn (by omega) (by omega) hA ha hh).1

/-- Selecting the endpoint costs one site in the strict prefix. -/
theorem fifths_band_high {n : ℕ} {A : Finset ℕ}
    (hd : 30 ∣ n) (hn : 10 ^ 20 ≤ n) (hA : A ⊆ Icc 1 (3 * n / 5)) (ha : Avoids A n)
    (hh : 10 ^ 20 * (Ioc (n / 6) (n / 5) \ (A ∩ Icc 1 (2 * n / 5 - 1))).card ≤ n) :
    A.card ≤ n / 5 + 1 := by
  have hsub : A ⊆ Icc 1 (n - (2 * n / 5 - 1) - 1) := by
    rwa [show n - (2 * n / 5 - 1) - 1 = 3 * n / 5 by omega]
  have := fifths_band_window_high hd hn (by omega) (by omega) hsub ha hh
  omega

end Erdos361.Reciprocal
