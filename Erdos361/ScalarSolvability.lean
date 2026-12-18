module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

public section

namespace Erdos361

/-- A linear congruence on a cyclic group is solvable exactly when the common
factor of its coefficient and modulus divides its target. -/
theorem scalar_congruence_solvable (n : ℕ) (s w : ℤ) :
    (∃ x : ZMod n, (s : ZMod n) * x = (w : ZMod n)) ↔ (n.gcd s.natAbs : ℤ) ∣ w := by
  change _ ↔ (Int.gcd (n : ℤ) s : ℤ) ∣ w
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub] at hx
    have hdiff := (Int.gcd_dvd_left (n : ℤ) s).trans hx
    have hprod := dvd_mul_of_dvd_left (Int.gcd_dvd_right (n : ℤ) s) z
    simpa using dvd_add hdiff hprod
  · rintro ⟨k, hk⟩
    refine ⟨((Int.gcdB (n : ℤ) s * k : ℤ) : ZMod n), ?_⟩
    rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub, hk, Int.gcd_eq_gcd_ab]
    exact ⟨Int.gcdA (n : ℤ) s * k, by ring⟩

end Erdos361
