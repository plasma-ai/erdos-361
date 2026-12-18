module

public import Erdos361.Exact.EighthRampExactFinite
import Erdos361.Exact.FifthRiseFinite
import Erdos361.Exact.FifthRiseReflected

/-! # Finite counts at the right endpoint of the order-eleven ramp -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The two competing constructions give independent lower bounds.
The holes in either the multiples of eleven or the first band of
order five give the matching upper bound. -/
theorem eighth_ramp_right_finite {n N : ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n)
    (hn : 10 ^ 20 ≤ n) (hl : 375 * n ≤ 1000 * N) (hu : 1000 * N ≤ 390 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → 4 * N ≤ 11 * (A.card + 100) + 6 * (n / 10) →
      10 ^ 12 * ((multiplesInInterval N 11 \ A).card + 1) ≤ n / 10 ∨
      10 ^ 20 * (Ioc (n / 6) (n / 5) \ A).card ≤ n) :
    intervalMaximumSize N n = max (N - 3 * n / 10 + 5) (finalRampCount 11 3 N n + 3) ∧
    intervalMaximumSize (n - N - 1) n =
      max (n / 5 + 1) (finalRampCount 11 6 (n - N - 1) n + 4) := by
  have hl' : 3 * n ≤ 8 * N := by omega
  have hu' : 5 * N + 20 ≤ 2 * n := by omega
  obtain ⟨h₁, h₂⟩ := eighth_ramp_lower hd h11 (by omega) hl hu
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_)
      (max_le (fifth_rise_lower hd hn hl' hu') h₁)
    intro A hA ha
    by_contra! h
    obtain ⟨hs, hbound⟩ := eighth_ramp_three hd h11 (by omega) hl hu hA ha (by omega)
    rw [inter_eq_left.mpr hA] at hs hbound
    rcases hc A hA ha hs with he | he
    · exact h.not_ge (le_max_of_le_right (hbound he))
    exact h.not_ge (le_max_of_le_left (fifth_rise_low hd hn hl' hu' hA ha (by omega) he))
  · refine le_antisymm (intervalMaximumSize_le ?_)
      (max_le (fifth_rise_lower_high hd hn hl' hu') h₂)
    intro A hA ha
    by_contra! h
    obtain ⟨hs, hbound⟩ := eighth_ramp_six hd h11 (by omega) hl hu hA ha (by omega)
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    rcases hc _ inter_subset_right hav hs with he | he
    · exact h.not_ge (le_max_of_le_right (hbound he))
    exact h.not_ge (le_max_of_le_left (fifth_rise_high hd hn hl' hu' hA ha he))

end Erdos361.Reciprocal
