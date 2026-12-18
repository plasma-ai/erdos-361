module

public import Erdos361.Exact.CriticalSeparation
import all Erdos361.Exact.FinalNineShape

/-!
# Confinement to the two bands of order five

A term in a gap before the midpoint admits a completion by five,
four or three distinct terms of the first band. The gap estimate
for order nine allows any number of summands from two through nine.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- A dense first band confines every term of the prefix to within D
of zero or one of the first two bands. -/
theorem fifths_band_local {n N D : ℕ} {A : Finset ℕ}
    (hd : 30 ∣ n) (hA : A ⊆ Icc 1 N) (hN : N + D ≤ 3 * (n / 6)) (ha : Avoids A n)
    (hD : 1200 ≤ D) (hH : 1000 * (Ioc (n / 6) (n / 5) \ A).card ≤ D) :
    ∀ x ∈ A, x ∈ Icc 1 D ∨ x ∈ Icc (n / 6 - D) (n / 5 + D) ∨
      x ∈ Icc (2 * (n / 6) - D) (2 * (n / 5) + D) := by
  intro x hx
  have hx' := mem_Icc.mp (hA hx)
  simp only [mem_Icc]
  by_contra h
  by_cases h₁ : x ≤ n / 5 + D
  · exact final_nine_gap ha hD hH hx (by omega) (k := 5) (by decide) (by decide)
      (by omega) (by omega)
  by_cases h₂ : x ≤ 2 * (n / 5) + D
  · exact final_nine_gap ha hD hH hx (by omega) (k := 4) (by decide) (by decide)
      (by omega) (by omega)
  exact final_nine_gap ha hD hH hx (by omega) (k := 3) (by decide) (by decide)
    (by omega) (by omega)

end Erdos361.Reciprocal
