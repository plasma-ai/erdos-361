module

public import Erdos361.Exact.Davis
public import Erdos361.Exact.RampFiveReal
public import Erdos361.Exact.ThirdExact
public import Erdos361.Exact.ThirdHigh
public import Erdos361.Exact.TwoThirds
public import Erdos361.Exact.HalfResidues
import Erdos361.Exact.ReciprocalExact
import Mathlib.Tactic.Linarith

/-!
# Exact values around the thirds on every residue class

Use the band count on multiples of sixty and the modular counts on
all remaining targets. At the two rational endpoints the separate
reciprocal and complementary theorems supply the exact rounding.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The lower value, including the reciprocal endpoint. -/
noncomputable def thirdValue (c : ℝ) (n : ℕ) : ℕ :=
  let M := ⌊c * n⌋₊
  if c = 1 / 3 then davisValue 3 n (n / 3)
  else if 60 ∣ n then M - n / 4 + 2 + triangularInverse (n - 3 * M + 2)
  else thirdOuterValue c n

/-- The reflected value, including the complementary endpoint. -/
noncomputable def twoThirdsValue (c : ℝ) (n : ℕ) : ℕ :=
  if c = 2 / 3 then
    if 6 ∣ n then n / 4 + 1 else residueValue c n
  else if 60 ∣ n then n / 4 + 1
  else thirdOuterValue c n

theorem third_all_exact {c : ℝ} (hc : 13 / 40 < c) (hc' : c ≤ 1 / 3) :
    ∀ᶠ n in atTop, maximumSizeReal c n = thirdValue c n := by
  rcases hc'.eq_or_lt with he | hl
  · subst c
    simpa [thirdValue] using maximumSizeReal_reciprocal_exact 3 (by decide)
  filter_upwards [maximumSizeReal_third_exact hc hc',
    third_outer_exact (by linarith : 1 / 4 < c) hl] with n h60 ho
  by_cases h : 60 ∣ n
  · simpa only [thirdValue, ite_eq_right hl.ne, ite_eq_left h] using h60 h
  · simpa only [thirdValue, ite_eq_right hl.ne, ite_eq_right h] using (ho h).1

theorem two_thirds_all_exact {c : ℝ} (hc : 2 / 3 ≤ c) (hc' : c < 27 / 40) :
    ∀ᶠ n in atTop, maximumSizeReal c n = twoThirdsValue c n := by
  rcases hc.eq_or_lt with he | hl
  · subst c
    filter_upwards [two_thirds_exact,
      residue_exact (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)] with n h6 ho
    by_cases h : 6 ∣ n
    · simpa [twoThirdsValue, h] using h6 h
    · simpa [twoThirdsValue, h] using ho h
  have ho := third_outer_exact (by linarith : 1 / 4 < 1 - c) (by linarith)
  rw [sub_sub_cancel] at ho
  filter_upwards [maximumSizeReal_third_high hc hc', ho] with n h60 hout
  by_cases h : 60 ∣ n
  · simpa only [twoThirdsValue, ite_eq_right hl.ne', ite_eq_left h] using h60 h
  · simpa only [twoThirdsValue, ite_eq_right hl.ne', ite_eq_right h] using (hout h).2

end Erdos361.Reciprocal
