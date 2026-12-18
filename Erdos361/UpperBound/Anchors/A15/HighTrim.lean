module

public import Erdos361.UpperBound.Anchors.A15.Statement
public import Erdos361.UpperBound.Rows.Row20.Basic

import Erdos361.UpperBound.Rows.T6.ShiftedStrip
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The physical shifted shell in the top part of the high range -/

@[expose] public section

open Filter

namespace Erdos361.A15

open Shared Row20

/-- The projected pure-six cap needed by the high proof at the geometric anchor. -/
def HighPureSixGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      highStart ≤ a → a ≤ exteriorStart → benchmark < P anchor →
      ∀ t : ℝ, 0 ≤ t → t ≤ anchor → 6 * t ≤ 1 + a → windowMass P a t ≤ 2 * a / 11

/-- The highest scale piece has a centered fourfold strip and a single
remaining donor, at the shifted cutoff `1/2 - S - 3a/2`. -/
theorem high_trim_shell (hdouble : DoubledGate) (hsix : HighPureSixGate)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 1223 / 20020 ≤ a) (ha₁ : a ≤ exteriorStart) (hex : benchmark < P anchor) :
    P anchor ≤ anchor - 1 / 4 - 3 * a / 44 + P (1 / 2 - anchor - 3 * a / 2) := by
  let t (i : ℕ) : ℝ := anchor - (i : ℝ) * a
  let z (i : ℕ) := windowMass P a (t i)
  let r : ℝ := (1 + a) / 2 - anchor
  let δ : ℝ := t 1 - r
  have ha : 0 < a := by linarith
  have hr₀ : 0 ≤ r := by norm_num [r, anchor]; linarith
  have hr₁ : r ≤ anchor := by norm_num [r, anchor, exteriorStart] at ha₁ ⊢; linarith
  have hδ : 0 ≤ δ := by unfold δ; norm_num [t, r, anchor, exteriorStart] at ha₁ ⊢; linarith
  have hrt : r ≤ t 1 := by dsimp [δ] at hδ; linarith
  have hs : (0 : ℝ) ≤ anchor := by norm_num [anchor]
  have hA : highStart ≤ a := (by norm_num [highStart] : highStart ≤ 1223 / 20020).trans ha₀
  have hz₀ : z 0 = windowMass P a anchor := by simp [z, t]
  have hpairs := hdouble U S P a hP hS hex (by linarith) anchor r hs le_rfl hr₀ hr₁ (by dsimp [r]; linarith)
  rw [← hz₀] at hpairs
  have ht₂₀ : 0 ≤ t 2 := by norm_num [t, anchor, exteriorStart] at ha₁ ⊢; linarith
  have ht₂₁ : t 2 ≤ anchor := by norm_num [t]; linarith
  have hv := hsix U S P a hP hS hA ha₁ hex (t 2) ht₂₀ ht₂₁ (by norm_num [anchor, t]; linarith)
  change z 2 ≤ 2 * a / 11 at hv
  have hcenter₁ : (1 - ((1 : ℕ) : ℝ) * a) / ((4 : ℕ) : ℝ) + δ / 2 = t 1 := by
    simp [δ, t, r]
    ring
  have hcenter₀ : (1 - ((1 : ℕ) : ℝ) * a) / ((4 : ℕ) : ℝ) - δ / 2 = r := by
    simp [δ, t, r]
    ring
  have hstrip := T6.shiftedCenteredStrip hP ha (h := 4) (j := 1) (ρ := δ / 2)
    (by decide) (by linarith) (by rwa [hcenter₀])
  rw [hcenter₁, hcenter₀] at hstrip
  have hmono := (windowMassBounds U S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha)).1
  have hshift := hmono (sub_le_sub_right hrt a)
  unfold windowMass at hshift
  have hshift' : P (t 3) - P (r - 2 * a) ≤ P (t 1 - a) - P (r - a) := by
    rw [show t 1 - a - a = t 3 by norm_num [t]; ring, show r - a - a = r - 2 * a by ring] at hshift
    linarith only [hshift]
  have hsum : P anchor = z 0 + z 1 + z 2 + P (t 3) := by
    have ht₀ : t 0 = anchor := by simp [t]
    have hstep (i : ℕ) : t i - a = t (i + 1) := by dsimp [t]; push_cast; ring
    simp only [z, windowMass, hstep]
    rw [ht₀]
    ring
  have hcharge : z 1 - windowMass P a r ≤ δ / 2 - P (t 3) + P (r - 2 * a) := by
    dsimp [z, windowMass]
    linarith only [hstrip, hshift']
  have hcmp : P anchor ≤ a / 2 + 2 * a / 11 + δ / 2 + P (r - 2 * a) := by
    linarith only [hsum, hpairs, hv, hcharge]
  have heq : r - 2 * a = 1 / 2 - anchor - 3 * a / 2 := by dsimp [r]; ring
  rw [heq] at hcmp
  norm_num [δ, t, r] at hcmp
  linarith only [hcmp]

end Erdos361.A15
