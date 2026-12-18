module

public import Erdos361.Exact.TenProfileDefs
import Erdos361.Exact.TenProfileLarge
import Erdos361.Exact.TenProfileLev
import Erdos361.Exact.TenProfilePositive
import Erdos361.Exact.TenProfileProjection
import Erdos361.Exact.TenProfileSmall
import Erdos361.Exact.TenProfileTail
import Erdos361.Exact.TenProfileThree
import Erdos361.Exact.TenProfileTwo
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# First-band stability at 3/10

The terminal interval from row two gives the projected sum bounds.
Excluding all but the three-window case fixes the minimum and the
last occupied point of the short prefix. Their separation equals the
whole mass of that prefix.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- On multiples of 420, the limiting mass and a dense terminal interval
suffice to force the entire first band. -/
theorem ten_profile_of_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (heq : P (3 / 10) = 3 / 55)
    (htail : P (3 / 10) - P (921 / 3080) = 3 / 10 - 921 / 3080) :
    P (1 / 10) - P (1 / 11) = 1 / 110 := by
  have ha := ten_profile_positive hP hS htail
  have hproj := ten_projection hP hS ha htail
  have hlo := ten_profile_small hP hS ha heq hproj
  have hhi := ten_profile_large hP hS heq hproj
  have hlev := ten_lev hP hS htail
  have hb : a < 1 / 10 := lt_of_not_ge fun h => ten_profile_two hP heq hproj hlev h hhi
  have hword := hproj [3 / 10, 3 / 10 - a, 3 / 10 - a]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, or_self]
        rintro z (rfl | rfl) <;> constructor <;> linarith)
    (by simp only [List.sum_cons, List.sum_nil]; linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, heq,
    show 3 / 10 - a - a = 3 / 10 - 2 * a by linarith] at hword
  have hp : 3 / 55 - a / 2 ≤ P (3 / 10 - 2 * a) := by linarith
  obtain ⟨hs, hm', hend⟩ := ten_lev_three hlo hb.le hp (hlev _ (by linarith))
  have hzero := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
    (1 / 11) hs.ge
  change P (a + 1 / 110) = P (3 / 10 - 2 * a) at hend
  rw [show a + 1 / 110 = 1 / 10 by linarith] at hend
  rw [hzero, sub_zero, hend, hm']

/-- A profile meeting the three-band construction fills the first
band and has exactly the mass of the construction. -/
theorem ten_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 3 / 55 ≤ P (3 / 10)) :
    P (3 / 10) = 3 / 55 ∧ P (1 / 10) - P (1 / 11) = 1 / 110 := by
  obtain ⟨heq, htail⟩ := ten_profile_tail hP hS hm
  have h420 : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
    hS.mono fun _ hn => ⟨(by decide : 420 ∣ 4620).trans hn.1, hn.2⟩
  exact ⟨heq, ten_profile_of_tail hP h420 heq htail⟩

end Erdos361.Reciprocal
