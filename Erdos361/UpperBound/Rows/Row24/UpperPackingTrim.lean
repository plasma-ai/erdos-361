module

public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The reflected trim of Row 24's upper packing words -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The amount by which the total cutoff of either repeated triple exceeds its budget. -/
noncomputable def packingTrim (s a : ℝ) : ℝ := max 0 (3 * s - 1 - 3 * a)

/-- The trim paid by the packing comparison at a lower bound for the donor top. -/
noncomputable def packingTrimCost (s a b : ℝ) : ℝ :=
  let ε := packingTrim s a
  let c := (b - (1 - 2 * s)) / 2
  if 0 ≤ c then max (ε / 2) (3 * ε / 4 - c) else 3 * ε / 4

/-- Charging the whole trimmed shell dominates the reflected trim cost. -/
theorem packingTrimCost_le (s a b : ℝ) : packingTrimCost s a b ≤ 3 * packingTrim s a / 4 := by
  dsimp only [packingTrimCost]
  split
  · have htrim : 0 ≤ packingTrim s a := le_max_left _ _
    exact max_le (by linarith only [htrim]) (by linarith)
  · exact le_rfl

private theorem window_trim_le (hP : StandingProfile U S P a) {r t : ℝ} (h : r ≤ t) :
    windowMass P a t - windowMass P a r ≤ P t - P r := by
  have hmono := profile_monotone hP.toIsProfile (sub_le_sub_right h a)
  unfold windowMass
  linarith

/-- The two truncated triples lose at most the weighted mass of the top shell.
The outer half of the shell is charged once, and its inner half only half as much. -/
theorem packing_trim_shell (hP : StandingProfile U S P a) {ε : ℝ} (hε : 0 ≤ ε) :
    (windowMass P a s - windowMass P a (s - ε)) / 2 +
      (windowMass P a s - windowMass P a (s - ε / 2)) / 2 ≤
    (P s - P (s - ε)) / 2 + (P s - P (s - ε / 2)) / 2 := by
  linarith only [window_trim_le hP (show s - ε ≤ s by linarith),
    window_trim_le hP (show s - ε / 2 ≤ s by linarith)]

/-- The elementary site charge suffices without a donor reflection. -/
theorem packing_trim_unconditional (hP : StandingProfile U S P a) {ε : ℝ} (hε : 0 ≤ ε) :
    (windowMass P a s - windowMass P a (s - ε)) / 2 +
      (windowMass P a s - windowMass P a (s - ε / 2)) / 2 ≤ 3 * ε / 4 := by
  have h₁ := profile_sub_le hP.toIsProfile (show s - ε ≤ s by linarith)
  have h₂ := profile_sub_le hP.toIsProfile (show s - ε / 2 ≤ s by linarith)
  linarith only [packing_trim_shell (s := s) hP hε, h₁, h₂]

/-- Reflection in the complement of an actual donor top sharpens the trim charge.
The donor's upper cutoff keeps the centre in the upper half of the trimmed shell. -/
theorem packing_trim_reflected (hP : StandingProfile U S P a) {y : ℕ → ℕ} {b b₀ : ℝ}
    (hy : IsActualPeriod U S y b) (hb : b ≤ s - 3 * a) (hb₀ : b₀ ≤ b)
    (hs : packingTrim s a ≤ s) :
    (windowMass P a s - windowMass P a (s - packingTrim s a)) / 2 +
      (windowMass P a s - windowMass P a (s - packingTrim s a / 2)) / 2 ≤ packingTrimCost s a b₀ := by
  let ε := packingTrim s a
  let c := (b - (1 - 2 * s)) / 2
  let c₀ := (b₀ - (1 - 2 * s)) / 2
  have hε : 0 ≤ ε := le_max_left _ _
  have hεs : ε ≤ s := hs
  have hbc : c₀ ≤ c := by dsimp [c₀, c]; linarith
  by_cases hc₀ : 0 ≤ c₀
  swap
  · simpa only [packingTrimCost, ε, c₀, ite_eq_right hc₀] using packing_trim_unconditional (s := s) hP hε
  have hc := hc₀.trans hbc
  have hce : c ≤ ε / 2 := by
    have he : 3 * s - 1 - 3 * a ≤ ε := le_max_right _ _
    dsimp [c]
    linarith
  obtain ⟨homit, hlim⟩ := omittedPeriodMultiple hP hy 1
  have hpair (l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) :
      (P r - P l) + (P (2 * (s - c) - l) - P (2 * (s - c) - r)) ≤ r - l := by
    refine pairCountOmittedLimit hP.toIsProfile homit ?_ hl hlr
    rw [show 2 * (s - c) = 1 - b by dsimp [c]; ring]
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, Nat.cast_one, one_mul]
      using hlim
  have hshell := packing_trim_shell (s := s) hP hε
  change _ ≤ if 0 ≤ c₀ then max (ε / 2) (3 * ε / 4 - c₀) else 3 * ε / 4
  rw [ite_eq_left hc₀]
  rcases le_total c (ε / 4) with hquarter | hquarter
  · apply le_max_of_le_right
    have hsym := hpair (s - 2 * c) s (by linarith) (by linarith)
    rw [show 2 * (s - c) - (s - 2 * c) = s by ring,
      show 2 * (s - c) - s = s - 2 * c by ring] at hsym
    have htop := profile_sub_le hP.toIsProfile (show s - ε / 2 ≤ s - 2 * c by linarith)
    have hbot := profile_sub_le hP.toIsProfile (show s - ε ≤ s - ε / 2 by linarith)
    linarith only [hshell, hsym, htop, hbot, hbc]
  · apply le_max_of_le_left
    have hfull := reflectedShell hP.toIsProfile (c := s - c)
      (t := s - ε) (s := s) (by linarith) (by linarith) hpair
    have hhalf := reflectedShell hP.toIsProfile (c := s - c)
      (t := s - ε / 2) (s := s) (by linarith) (by linarith) hpair
    rw [max_eq_left (by linarith)] at hfull
    rw [max_eq_right (by linarith)] at hhalf
    linarith only [hshell, hfull, hhalf]

end Erdos361.Row24
