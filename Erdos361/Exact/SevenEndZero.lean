module

public import Erdos361.UpperBound.General.Labels
import Erdos361.Exact.SevenEndZeroPair
import Erdos361.Exact.SevenEndZeroWindows

/-! # Zero minimum scale at eleven twenty-fourths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At zero minimum scale the reversed windows force a saturated
pair, so an extremal prefix fills the multiples of seven. -/
theorem seven_end_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : StandingProfile U S P 0) (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 1 / 8 ≤ P (11 / 24)) :
    ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S (11 / 24) 7 μ lam ∧ μ 0 = 11 / 24 := by
  obtain ⟨e, b, C, he, hc, hcard, hmiss, htgt, htail⟩ := seven_end_windows hP hS hm
  exact (seven_end_pair hP (hS.mono fun _ h => h.1) le_rfl hm he hc hcard hmiss htgt htail).2

end Erdos361.Reciprocal
