module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.ZeroAffine
import Erdos361.UpperBound.Rows.Row13.Row
import Erdos361.UpperBound.Rows.Row18.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality at zero minimum scale on the quarter bound

The profile increments are nondecreasing under rightward translation.
If the quarter bound remains valid past a point of equality, short
increments throughout the prefix cost at most a quarter of their length.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A quarter upper bound to the right of an equality forces the
matching lower bound at every smaller cutoff. -/
theorem four_zero_mass {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s b t : ℝ}
    (hP : StandingProfile U S P 0) (hx : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hs : s < b) (hupper : ∀ u : ℝ, s ≤ u → u ≤ b → P u ≤ u / 4)
    (hmass : s / 4 ≤ P s) (ht : 0 ≤ t) (hts : t ≤ s) : t / 4 ≤ P t := by
  have h := zero_affine_left (q := 1 / 4) (r := 0) hP hx hs
    (fun u hu hv => by linarith [hupper u hu hv]) (by linarith) ht hts
  linarith

/-- The quarter prefix has limiting mass at least one sixteenth on
the open row for multiples of thirty. -/
theorem four_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 1 / 3 < s) (hs1 : s < 2 / 5) (ha : a = 0) (hmass : s / 4 ≤ P s) :
    1 / 16 ≤ P (1 / 4) := by
  subst a
  have h := four_zero_mass hP (hS.mono fun _ h => h.2) hs1
    (fun _ hu hv => row13_profile_le hP hS (hs0.le.trans hu) hv) hmass
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by linarith)
  linarith

/-- On multiples of 210 the same implication extends up to four ninths. -/
theorem four_zero_right {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 2 / 5 ≤ s) (hs1 : s < 4 / 9) (ha : a = 0) (hmass : s / 4 ≤ P s) :
    1 / 16 ≤ P (1 / 4) := by
  subst a
  have hupper (u : ℝ) (hu : s ≤ u) (hv : u ≤ 4 / 9) : P u ≤ u / 4 :=
    (Row18.scaled_all (hs0.trans hu) hv).profile_le hP hS le_rfl (by linarith)
  have h := four_zero_mass hP (hS.mono fun _ h => h.2) hs1 hupper hmass
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by linarith)
  linarith

end Erdos361.Reciprocal
