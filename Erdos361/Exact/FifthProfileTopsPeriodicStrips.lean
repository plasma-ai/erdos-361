module

public import Erdos361.UpperBound.Outer.LowBands.HalfStripsExact
import all Erdos361.UpperBound.Outer.LowBands.Band5PeriodicStripBounds

/-! # A strict four-strip bound at the fifth join -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The paired widths have combined length at most the cutoff. Keeping
the number of whole periods near the breakpoints gives a strict saving
over the order-eleven budget of 11/4. -/
theorem fifth_profile_four_strips {x E y z : ℕ} (hx : 0 < x) (hxE : x ≤ E)
    (hy : y ≤ E - x) (hz : z ≤ E - x) (hyz : y + z ≤ E) :
    7 * (halfStripLength x (E - x) + halfStripLength x (E / 2) +
      halfStripLength x y + halfStripLength x z) ≤ 19 * E := by
  have h₀ := twice_halfStripLength_le x (E - x)
  have h₁ := twice_halfStripLength_le x (E / 2)
  have h₂ := twice_halfStripLength_le x y
  have h₃ := twice_halfStripLength_le x z
  by_cases h5 : 5 * x ≤ E
  · omega
  by_cases h4 : 4 * x ≤ E
  · have hq : E / 2 / x = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h := (halfStripLength_linearBounds x (E / 2)).2
    rw [hq, Nat.mul_comm x 2] at h
    omega
  have hshort (w : ℕ) (hw : w < x) :
      halfStripLength x w ≤ x ∧ halfStripLength x w ≤ 2 * w := by
    simpa only [Nat.div_eq_of_lt hw, Nat.zero_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero] using
      halfStripLength_linearBounds x w
  have hone (w : ℕ) (hlo : x ≤ w) (hhi : w < 2 * x) :
      halfStripLength x w ≤ 2 * x ∧ halfStripLength x w + x ≤ 2 * w := by
    have hq : w / x = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simpa only [hq, Nat.reduceAdd, Nat.mul_one, Nat.mul_comm x 2] using halfStripLength_linearBounds x w
  by_cases h3 : 3 * x ≤ E
  · have hq : (E - x) / x = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h := halfStripLength_linearBounds x (E - x)
    rw [hq, Nat.mul_comm x 2, show 2 + 1 = 3 by rfl, Nat.mul_comm x 3] at h
    have h' := (hone (E / 2) (by omega) (by omega)).1
    omega
  by_cases h2 : 2 * x ≤ E
  · have h := (hone (E - x) (by omega) (by omega)).1
    have h' := (hone (E / 2) (by omega) (by omega)).2
    have hpair : halfStripLength x y + halfStripLength x z ≤ 2 * (E - x) := by
      rcases lt_or_ge y x with hy' | hy' <;> rcases lt_or_ge z x with hz' | hz'
      · have := (hshort y hy').1
        have := (hshort z hz').1
        omega
      · have := (hshort y hy').1
        have := (hone z hz' (by omega)).2
        omega
      · have := (hone y hy' (by omega)).2
        have := (hshort z hz').1
        omega
      · have := (hone y hy' (by omega)).2
        have := (hone z hz' (by omega)).2
        omega
    omega
  · have := hshort (E - x) (by omega)
    have := (hshort (E / 2) (by omega)).1
    have := hshort y (by omega)
    have := hshort z (by omega)
    omega

end Erdos361.Reciprocal
