module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row1.QuarterCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

import all Erdos361.Exact.TenProfileLarge

/-! # Quarter cap and reflection at the start of the two bands -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- At equality the quarter cap leaves at least one full band of
mass in the prefix below the last window. -/
theorem two_band_quarter (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (79 / 280) = 1 / 20) (ha : 1 / 10 ≤ a) (hu : a ≤ 9 / 70) :
    1 / 56 ≤ P (79 / 280 - a) := by
  have hx := leastPositive_actualPeriod hP (by linarith)
  have hcap : windowMass P a ((1 + a) / 4) ≤ a / 4 := by
    by_contra! hgt
    have h := (Row1.prefix_le_of_quarter_excess hP (hS.mono fun _ hn => hn.1) hx le_rfl
      (by linarith) (by linarith) (by linarith) hgt).2
    rw [max_eq_right (show (0 : ℝ) ≤ 79 / 280 - 2 * a by linarith)] at h
    linarith
  obtain ⟨-, hlip, -⟩ := windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile hx
  have htop := hlip _ _ (show (1 + a) / 4 ≤ 79 / 280 by linarith)
  unfold windowMass at htop hcap
  linarith

/-- For large minima the reflection bound through three tenths
also bounds every prefix through two sevenths. -/
theorem two_band_reflection (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 1 / 5 ≤ a) {s : ℝ} (hs : s ≤ 2 / 7) : P s ≤ 1 / 20 := by
  have h2 := hS.mono fun _ hn => (by decide : 2 ∣ 420).trans hn.1
  exact (profile_monotone hP.toIsProfile (show s ≤ 3 / 10 by linarith)).trans
    (ten_half_reflect hP h2 ha)

end Erdos361.Reciprocal
