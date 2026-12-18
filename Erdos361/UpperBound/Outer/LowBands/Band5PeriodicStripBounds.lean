module

public import Erdos361.UpperBound.Outer.LowBands.HalfStripsExact
import Mathlib.Tactic.IntervalCases

/-! # Exact sparse strip widths for band five

At order nine, the two nonzero labels occupy strips above one half and one third
of the cutoff. At order eleven, two labels have an absent sum, so their strip widths
add to at most the cutoff. The remaining labels use the strips above the least
positive element and half the cutoff. At order sixteen, two absent triples and
one absent double are enough when at most five labels are occupied.
-/

@[expose] public section

namespace Erdos361

/-- The remainder costs at most its width plus half a period in the doubled count. -/
private theorem twice_halfStripLength_le (x w : ℕ) :
    2 * halfStripLength x w ≤ 2 * w + x := by
  have h := Nat.mod_add_div w x
  rw [halfStripLength]
  rcases le_total (2 * (w % x)) x with hl | hr
  · rw [min_eq_right hl]
    omega
  · rw [min_eq_left hr]
    omega

/-- Each fixed number of full periods gives the two linear bounds on the final strip. -/
private theorem halfStripLength_linearBounds (x w : ℕ) :
    halfStripLength x w ≤ x * (w / x + 1) ∧
    halfStripLength x w + x * (w / x) ≤ 2 * w := by
  have h := Nat.mod_add_div w x
  have h₁ := min_le_left x (2 * (w % x))
  have h₂ := min_le_right x (2 * (w % x))
  rw [halfStripLength, Nat.mul_add, Nat.mul_one]
  omega

/-- The exact doubled strips of widths `E - x`, `E / 2`, and `2E / 3` fit within
`9E / 4`. -/
theorem halfStripLength_band5_nine_le {x E : ℕ} (hx : 0 < x) (hxE : x ≤ E) :
    4 * (halfStripLength x (E - x) + halfStripLength x (E / 2) +
      halfStripLength x (2 * E / 3)) ≤ 9 * E := by
  by_cases hx6 : 6 * x ≤ E
  · have h0 := twice_halfStripLength_le x (E - x)
    have h1 := twice_halfStripLength_le x (E / 2)
    have h2 := twice_halfStripLength_le x (2 * E / 3)
    omega
  -- For a period above a sixth of the cutoff, the three quotients are bounded.
  set q₀ := (E - x) / x
  set q₁ := (E / 2) / x
  set q₂ := (2 * E / 3) / x
  have hq₀ : q₀ < 5 := (Nat.div_lt_iff_lt_mul hx).mpr (by omega)
  have hq₁ : q₁ < 3 := (Nat.div_lt_iff_lt_mul hx).mpr (by omega)
  have hq₂ : q₂ < 4 := (Nat.div_lt_iff_lt_mul hx).mpr (by omega)
  have hr₀ : (E - x) % x + x * q₀ = E - x := Nat.mod_add_div _ _
  have hr₁ : (E / 2) % x + x * q₁ = E / 2 := Nat.mod_add_div _ _
  have hr₂ : (2 * E / 3) % x + x * q₂ = 2 * E / 3 := Nat.mod_add_div _ _
  have h₀ : halfStripLength x (E - x) = x * q₀ + min x (2 * ((E - x) % x)) := rfl
  have h₁ : halfStripLength x (E / 2) = x * q₁ + min x (2 * ((E / 2) % x)) := rfl
  have h₂ : halfStripLength x (2 * E / 3) = x * q₂ + min x (2 * ((2 * E / 3) % x)) := rfl
  have hmin₀ := min_le_left x (2 * ((E - x) % x))
  have hmin₀' := min_le_right x (2 * ((E - x) % x))
  have hmin₁ := min_le_left x (2 * ((E / 2) % x))
  have hmin₁' := min_le_right x (2 * ((E / 2) % x))
  have hmin₂ := min_le_left x (2 * ((2 * E / 3) % x))
  have hmin₂' := min_le_right x (2 * ((2 * E / 3) % x))
  rw [h₀, h₁, h₂]
  interval_cases q₀ <;> interval_cases q₁ <;> interval_cases q₂ <;> omega

/-- The four exact doubled strips for the order-eleven paired comparison fit within
`11 E / 4`. -/
theorem halfStripLength_band5_eleven_le {x E y z : ℕ} (_hx : 0 < x) (hxE : x ≤ E)
    (hy : y ≤ E - x) (hz : z ≤ E - x) (hyz : y + z ≤ E) :
    4 * (halfStripLength x (E - x) + halfStripLength x (E / 2) +
      halfStripLength x y + halfStripLength x z) ≤ 11 * E := by
  by_cases hx4 : 4 * x ≤ E
  · have h0 := twice_halfStripLength_le x (E - x)
    have h1 := twice_halfStripLength_le x (E / 2)
    have h2 := twice_halfStripLength_le x y
    have h3 := twice_halfStripLength_le x z
    omega
  have hshort (w : ℕ) (hw : w < x) :
      halfStripLength x w ≤ x ∧ halfStripLength x w ≤ 2 * w := by
    simpa only [Nat.div_eq_of_lt hw, Nat.zero_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero] using
      halfStripLength_linearBounds x w
  have hone (w : ℕ) (hlo : x ≤ w) (hhi : w < 2 * x) :
      halfStripLength x w ≤ 2 * x ∧ halfStripLength x w + x ≤ 2 * w := by
    have hq : w / x = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simpa only [hq, Nat.reduceAdd, Nat.mul_one, Nat.mul_comm x 2] using halfStripLength_linearBounds x w
  by_cases hx3 : 3 * x ≤ E
  · -- The first strip uses two full periods and the second uses one.
    have hq : (E - x) / x = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h0 := (halfStripLength_linearBounds x (E - x)).2
    rw [hq, Nat.mul_comm x 2] at h0
    have h1 := (hone (E / 2) (by omega) (by omega)).1
    have h2 := twice_halfStripLength_le x y
    have h3 := twice_halfStripLength_le x z
    omega
  by_cases hx2 : 2 * x ≤ E
  · have h0 := (hone (E - x) (by omega) (by omega)).1
    have h1 := (hone (E / 2) (by omega) (by omega)).2
    -- A paired width below a full period costs at most one doubled half-period.
    have hpair : halfStripLength x y + halfStripLength x z ≤ 2 * (E - x) := by
      rcases lt_or_ge y x with hy' | hy' <;> rcases lt_or_ge z x with hz' | hz'
      · have h2 := (hshort y hy').1
        have h3 := (hshort z hz').1
        omega
      · have h2 := (hshort y hy').1
        have h3 := (hone z hz' (by omega)).2
        omega
      · have h2 := (hone y hy' (by omega)).2
        have h3 := (hshort z hz').1
        omega
      · have h2 := (hone y hy' (by omega)).2
        have h3 := (hone z hz' (by omega)).2
        omega
    omega
  · have h0 := hshort (E - x) (by omega)
    have h1 := (hshort (E / 2) (by omega)).1
    have h2 := hshort y (by omega)
    have h3 := hshort z (by omega)
    omega

private theorem halfStripLength_mono {x y z : ℕ} (hyz : y ≤ z) :
    halfStripLength x y ≤ halfStripLength x z := by
  have hq : y / x ≤ z / x := Nat.div_le_div_right hyz
  rw [halfStripLength, halfStripLength]
  rcases lt_or_eq_of_le hq with hq | hq
  · have hmul := Nat.mul_le_mul_left x (Nat.succ_le_of_lt hq)
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
    exact ((Nat.add_le_add_left (min_le_left x (2 * (y % x))) _).trans hmul).trans (Nat.le_add_right _ _)
  · have hy := Nat.mod_add_div y x
    have hz := Nat.mod_add_div z x
    rw [hq] at hy ⊢
    have hm : y % x ≤ z % x := by omega
    exact Nat.add_le_add_left (min_le_min_left x (Nat.mul_le_mul_left 2 hm)) _

private theorem halfStripLength_afterLargePeriod_le {x E : ℕ} (hx : 0 < x) (hxE : x ≤ E)
    (hlarge : E ≤ 3 * x) : 5 * halfStripLength x (E - x) ≤ 4 * E := by
  set q := (E - x) / x
  have hq : q < 3 := (Nat.div_lt_iff_lt_mul hx).mpr (by omega)
  have hr : (E - x) % x + x * q = E - x := Nat.mod_add_div _ _
  have hrx : (E - x) % x < x := Nat.mod_lt _ hx
  have h : halfStripLength x (E - x) = x * q + min x (2 * ((E - x) % x)) := rfl
  have hmin := min_le_left x (2 * ((E - x) % x))
  have hmin' := min_le_right x (2 * ((E - x) % x))
  rw [h]
  interval_cases q <;> omega

/-- **Five labels with a double and two triples absent.** The order-sixteen budget holds
when two labels start at the least positive element and the remaining three above the
corresponding pure-word cutoffs. -/
theorem halfStripLength_band5_sixteen_le {x E : ℕ} (hx : 0 < x) (hxE : x ≤ E) :
    2 * halfStripLength x (E - x) + 2 * halfStripLength x (min (E - x) (2 * E / 3)) +
      halfStripLength x (min (E - x) (E / 2)) ≤ 4 * E := by
  rcases le_or_gt (3 * x) E with h | h
  · have h0 := twice_halfStripLength_le x (E - x)
    have h1 := twice_halfStripLength_le x (min (E - x) (2 * E / 3))
    have h2 := twice_halfStripLength_le x (min (E - x) (E / 2))
    have hmin1 := min_le_right (E - x) (2 * E / 3)
    have hmin2 := min_le_right (E - x) (E / 2)
    omega
  · have h0 := halfStripLength_afterLargePeriod_le hx hxE h.le
    have h1 := halfStripLength_mono (x := x) (min_le_left (E - x) (2 * E / 3))
    have h2 := halfStripLength_mono (x := x) (min_le_left (E - x) (E / 2))
    omega

/-- Five labels at order seventeen fit with a double and three other words of length
at most three absent. -/
theorem halfStripLength_band5_seventeen_five_le {x E : ℕ} (hx : 0 < x) (hxE : x ≤ E) :
    4 * (halfStripLength x (E - x) + 3 * halfStripLength x (min (E - x) (2 * E / 3)) +
      halfStripLength x (min (E - x) (E / 2))) ≤ 17 * E := by
  rcases le_or_gt (2 * x) E with h | h
  · have h0 := twice_halfStripLength_le x (E - x)
    have h1 := twice_halfStripLength_le x (min (E - x) (2 * E / 3))
    have h2 := twice_halfStripLength_le x (min (E - x) (E / 2))
    have hmin1 := min_le_right (E - x) (2 * E / 3)
    have hmin2 := min_le_right (E - x) (E / 2)
    omega
  · have h0 := halfStripLength_afterLargePeriod_le hx hxE (by omega)
    have h1 := halfStripLength_mono (x := x) (min_le_left (E - x) (2 * E / 3))
    have h2 := halfStripLength_mono (x := x) (min_le_left (E - x) (E / 2))
    omega

/-- At order seventeen, six labels fit when the absent pure words give the onset
fractions `0`, `1/6`, `1/3`, `1/2`, `1/2`, and `1/2`. -/
theorem halfStripLength_band5_seventeen_six_le {x E : ℕ} (hx : 0 < x) (hxE : x ≤ E) :
    4 * (halfStripLength x (E - x) + halfStripLength x (min (E - x) (5 * E / 6)) +
      halfStripLength x (min (E - x) (2 * E / 3)) +
      3 * halfStripLength x (min (E - x) (E / 2))) ≤ 17 * E := by
  by_cases h8 : 8 * x ≤ E
  · have h0 := twice_halfStripLength_le x (E - x)
    have h1 := twice_halfStripLength_le x (min (E - x) (5 * E / 6))
    have h2 := twice_halfStripLength_le x (min (E - x) (2 * E / 3))
    have h3 := twice_halfStripLength_le x (min (E - x) (E / 2))
    have hmin1 := min_le_right (E - x) (5 * E / 6)
    have hmin2 := min_le_right (E - x) (2 * E / 3)
    have hmin3 := min_le_right (E - x) (E / 2)
    omega
  by_cases h6 : 6 * x ≤ E
  · rw [min_eq_right (by omega : 5 * E / 6 ≤ E - x), min_eq_right (by omega : 2 * E / 3 ≤ E - x),
      min_eq_right (by omega : E / 2 ≤ E - x)]
    set q₀ := (E - x) / x with hdef₀
    set q₁ := (5 * E / 6) / x with hdef₁
    set q₂ := (2 * E / 3) / x with hdef₂
    set q₃ := (E / 2) / x with hdef₃
    have hq₀lo : 5 ≤ q₀ := (Nat.le_div_iff_mul_le hx).mpr (by omega)
    have hq₀hi : q₀ < 7 := (Nat.div_lt_iff_lt_mul hx).mpr (by omega)
    have hq₁lo : 5 ≤ q₁ := (Nat.le_div_iff_mul_le hx).mpr (by omega)
    have hq₁hi : q₁ < 7 := (Nat.div_lt_iff_lt_mul hx).mpr (by omega)
    have hq₂lo : 4 ≤ q₂ := (Nat.le_div_iff_mul_le hx).mpr (by omega)
    have hq₂hi : q₂ < 6 := (Nat.div_lt_iff_lt_mul hx).mpr (by omega)
    have hq₃ : q₃ = 3 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h0 := halfStripLength_linearBounds x (E - x)
    have h1 := halfStripLength_linearBounds x (5 * E / 6)
    have h2 := halfStripLength_linearBounds x (2 * E / 3)
    have h3 := halfStripLength_linearBounds x (E / 2)
    rw [← hdef₀] at h0
    rw [← hdef₁] at h1
    rw [← hdef₂] at h2
    rw [← hdef₃] at h3
    rw [hq₃] at h3
    interval_cases q₀ <;> interval_cases q₁ <;> interval_cases q₂ <;> omega
  by_cases h3 : 3 * x ≤ E
  · rw [min_eq_left (by omega : E - x ≤ 5 * E / 6), min_eq_right (by omega : 2 * E / 3 ≤ E - x),
      min_eq_right (by omega : E / 2 ≤ E - x)]
    set q₀ := (E - x) / x with hdef₀
    set q₁ := (2 * E / 3) / x with hdef₁
    set q₂ := (E / 2) / x with hdef₂
    have hq₀lo : 2 ≤ q₀ := (Nat.le_div_iff_mul_le hx).mpr (by omega)
    have hq₀hi : q₀ < 5 := (Nat.div_lt_iff_lt_mul hx).mpr (by omega)
    have hq₁lo : 2 ≤ q₁ := (Nat.le_div_iff_mul_le hx).mpr (by omega)
    have hq₁hi : q₁ < 4 := (Nat.div_lt_iff_lt_mul hx).mpr (by omega)
    have hq₂lo : 1 ≤ q₂ := (Nat.le_div_iff_mul_le hx).mpr (by omega)
    have hq₂hi : q₂ < 3 := (Nat.div_lt_iff_lt_mul hx).mpr (by omega)
    have h0 := halfStripLength_linearBounds x (E - x)
    have h1 := halfStripLength_linearBounds x (2 * E / 3)
    have h2 := halfStripLength_linearBounds x (E / 2)
    rw [← hdef₀] at h0
    rw [← hdef₁] at h1
    rw [← hdef₂] at h2
    interval_cases q₀ <;> interval_cases q₁ <;> interval_cases q₂ <;> omega
  by_cases h2 : 2 * x ≤ E
  · rw [min_eq_left (by omega : E - x ≤ 5 * E / 6), min_eq_left (by omega : E - x ≤ 2 * E / 3),
      min_eq_right (by omega : E / 2 ≤ E - x)]
    have hq₀ : (E - x) / x = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hq₁ : (E / 2) / x = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h0 := halfStripLength_linearBounds x (E - x)
    have h1 := halfStripLength_linearBounds x (E / 2)
    rw [hq₀] at h0
    rw [hq₁] at h1
    omega
  · rw [min_eq_left (by omega : E - x ≤ 5 * E / 6), min_eq_left (by omega : E - x ≤ 2 * E / 3),
      min_eq_left (by omega : E - x ≤ E / 2)]
    have hq : (E - x) / x = 0 := Nat.div_eq_of_lt (by omega)
    have h0 := halfStripLength_linearBounds x (E - x)
    rw [hq] at h0
    omega

end Erdos361
