module

public import Erdos361.Exact.CriticalSeparation
import all Erdos361.Exact.FinalNineShape

/-!
# Confinement to the three bands of order eight

A term in a gap after band j can be completed to the target
by 8 - j distinct terms of the dense first band.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Every prefix term lies within D of zero or one of the first three bands. -/
theorem eighth_plateau_local {n N D : ℕ} {A : Finset ℕ}
    (_hd : 420 ∣ n) (hn : 10 ^ 10 ≤ n) (hD : D = n / 100000) (hu : 5 * N ≤ 2 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 10 * (Ioc (n / 9) (n / 8) \ A).card ≤ n) :
    ∀ x ∈ A, x ∈ Icc 1 D ∨ x ∈ Icc (n / 9 - D) (n / 8 + D) ∨
      x ∈ Icc (2 * n / 9 - D) (2 * n / 8 + D) ∨
      x ∈ Icc (3 * n / 9 - D) (3 * n / 8 + D) := by
  have hD' : 1200 ≤ D := by omega
  have hH : 1000 * (Ioc (n / 9) (n / 8) \ A).card ≤ D := by omega
  intro x hx
  have hx' := mem_Icc.mp (hA hx)
  simp only [mem_Icc]
  by_contra h
  by_cases h₁ : x ≤ n / 8 + D
  · exact final_nine_gap ha hD' hH hx (by omega) (k := 8) (by decide) (by decide)
      (by omega) (by omega)
  by_cases h₂ : x ≤ 2 * n / 8 + D
  · exact final_nine_gap ha hD' hH hx (by omega) (k := 7) (by decide) (by decide)
      (by omega) (by omega)
  by_cases h₃ : x ≤ 3 * n / 8 + D
  · exact final_nine_gap ha hD' hH hx (by omega) (k := 6) (by decide) (by decide)
      (by omega) (by omega)
  exact final_nine_gap ha hD' hH hx (by omega) (k := 5) (by decide) (by decide)
    (by omega) (by omega)

end Erdos361.Reciprocal
