module

public import Erdos361.UpperBound.General.RankAggregation
public import Erdos361.UpperBound.General.PhaseEnvelope

/-! # The integral envelope for large-order ranks -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Erdos361

/-- **Integral bound on the ranks.** A nondecreasing lower step bound on the unpaired ranks
converts their contribution to the early integral. The unpaired count is the same as in the
finite rank envelope. -/
theorem labelMass_le_stepIntegralEnvelope {e E₀ ν Q : ℕ} {P s a₀ ell β : ℝ}
    (G : ℝ → ℝ) (hG : Monotone G) (hE₀ : 0 < E₀) (hE : E₀ ≤ e) (hQ : ν + 1 ≤ Q)
    (hβ : (Q : ℝ) - 1 ≤ β * e) (hbase : a₀ ≤ ell / 2) (hcutoff : ell / 2 ≤ s)
    (hmass : (e : ℝ) * P ≤ s - a₀ +
      (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν Q), (s - G ((j : ℝ) / e))) +
      ((ν - unpairedRankCount ν Q : ℕ) : ℝ) * (s - ell / 2)) :
    let z := (unpairedRankCount ν Q : ℝ) / e
    0 ≤ z ∧ z ≤ β / 2 ∧
      P ≤ (s - a₀) / E₀ + (∫ t in 0..z, (s - G t)) + (β - 2 * z) * (s - ell / 2) := by
  let m := unpairedRankCount ν Q
  let f (t : ℝ) := s - G t
  have hanti : Antitone f := fun _ _ h => sub_le_sub_left (hG h) _
  have he : (0 : ℝ) < e := by exact_mod_cast hE₀.trans_le hE
  have hsum : (∑ j ∈ Finset.range m, f (((j : ℝ) + 1) / e)) =
      ∑ j ∈ Finset.Icc 1 m, f ((j : ℝ) / e) := by
    apply Finset.sum_bij (fun j _ => j + 1)
    · intro j hj
      exact Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩
    · intro j _ j' _ hj
      omega
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      simp only [Nat.cast_add, Nat.cast_one]
  apply labelMass_le_integralRankEnvelope hE₀ hE hQ hβ hbase hcutoff _ hmass
  change (∑ j ∈ Finset.Icc 1 m, f ((j : ℝ) / e)) / e ≤ ∫ t in 0..(m / e), f t
  rw [← hsum, Finset.sum_div]
  exact rankRightRectangles_le_integral hanti he m

end Erdos361
