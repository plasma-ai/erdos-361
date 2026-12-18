module

public import Erdos361.Exact.SevenEarlyData
public import Erdos361.Exact.SevenEarlyTests
import Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Mathlib.Tactic.Linarith

/-! # Two equal periods at tiny minima below eight twenty-sevenths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The larger adjacent period can be used twice. The extra rounding
cost still leaves the remainder in the overlap or below one sixth
with enough mass for the second prefix test. -/
theorem seven_early_tiny {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : SevenEarlyData U S P a s) (ha : a ≤ 1 / 100) :
    ∃ y w : ℕ → ℕ, ∃ u v : ℝ, IsActualPeriod U S y u ∧ IsActualPeriod U S w v ∧
      a ≤ u ∧ u ≤ v ∧ u + v ≤ s ∧ 4 * s - 1 ≤ u + v + u ∧
      ((1 / 6 ≤ s - (u + v) ∧ s - (u + v) ≤ 37 / 150) ∨
        (4 * s - 1 ≤ u + v + u / 2 + 3 * a / 4 ∧ (27 / 100 ≤ s ∨ 1 / 25 ≤ a) ∧
          SevenEarlyTests s a (s - (u + v)) ((2 * s - 1 / 6) / 7 - 151 / 600 * (u + v)))) := by
  have hl := D.hl
  have hu := D.hu
  obtain ⟨_, w, _, v, _, hw, hlo, hhi, hle, hgap⟩ :=
    T7.exists_adjacentPeriods D.hP D.hx D.ha le_rfl
      (show a < 2 * (4 * s - 1) / 5 by linarith)
  have hv : 2 * (4 * s - 1) / 5 ≤ v := by linarith
  have hv' : v ≤ 2 * (4 * s - 1) / 5 + a := by linarith
  refine ⟨w, w, v, v, hw, hw, by linarith, le_rfl, by linarith, by linarith, ?_⟩
  rcases le_total (1 / 6) (s - (v + v)) with h | h
  · exact Or.inl ⟨h, by linarith⟩
  · exact Or.inr ⟨by linarith [D.ha], Or.inl (by linarith), Or.inr (Or.inl ⟨h, by linarith⟩)⟩

end Erdos361.Reciprocal
