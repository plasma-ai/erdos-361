module

public import Erdos361.UpperBound.Anchors.A15.Statement
public import Erdos361.UpperBound.Anchors.A15.DonorGeometry

import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The actual donor in the lower exterior range -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20

open A15 Shared

/-- Strict excess in the lower exterior strip gives a positive donor with
step times parameter at most four. Through `S/4` its residue is zero even
at the seam where the second multiple enters the limiting donor. -/
theorem exterior_donor_of_excess (hdouble : DoubledGate) {U : Ultrafilter ℕ}
    {F : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U F P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (F n))
    (hal : exteriorStart ≤ a) (har : a ≤ anchor / 3) (hex : benchmark < P anchor) :
    benchmark - a / 2 < P (anchor - 2 * a) ∧
      ∃ D : DonorGeometry U F a (anchor - 2 * a) (P (anchor - 2 * a)),
        D.step * D.parameter ≤ 4 ∧ D.step ∣ 420 ∧ (a ≤ anchor / 4 → D.residue = 0) := by
  let t := anchor - 2 * a
  let p := P t
  have ha : 0 < a := by norm_num [exteriorStart] at hal; linarith
  have hlow : (27 / 1000 : ℝ) ≤ a := by norm_num [exteriorStart] at hal; linarith
  have hS : 0 ≤ anchor := by norm_num [anchor]
  have hV : 0 ≤ anchor - a := by linarith only [hS, har]
  have hbudget : 2 * (anchor + (anchor - a)) ≤ 1 + a := by
    norm_num [anchor, exteriorStart] at hal ⊢
    linarith only [hal]
  have hpair := hdouble U F P a hP hclass hex hlow anchor (anchor - a) hS le_rfl hV
    (sub_le_self _ ha.le) hbudget
  have hpf : benchmark - a / 2 < p := by
    unfold windowMass at hpair
    rw [show anchor - a - a = t by dsimp [t]; ring] at hpair
    linarith only [hpair, hex]
  have hp : 0 < p := by norm_num [benchmark, anchor] at hpf har; linarith only [hpf, har]
  have ht : 0 ≤ t := by dsimp [t]; linarith only [hS, har]
  obtain ⟨D, hD⟩ := exists_donorGeometry_at_cutoff hP ht hp (hclass.mono fun _ hn => hn.2)
  have hdk : D.step * D.parameter ≤ 4 := by
    by_contra! hh
    have h₀ : (5 : ℝ) ≤ (D.step : ℝ) * D.parameter := by exact_mod_cast hh
    have h₁ := D.packing.1
    have h₂ := D.packing.2.2
    change (D.step : ℝ) * D.parameter * p ≤ D.span at h₁
    change D.span ≤ anchor - 2 * a - a at h₂
    norm_num [anchor, benchmark, exteriorStart] at h₂ hpf hal
    linarith only [mul_le_mul_of_nonneg_right h₀ hp.le, h₁, h₂, hpf, hal]
  have hd4 := (Nat.le_mul_of_pos_right D.step D.positive.2).trans hdk
  have hdpos : 0 < D.step := D.positive.1
  have hsteps : ∀ e : Fin 5, 0 < e.val → e.val ∣ 420 := by decide +kernel
  have hdv : D.step ∣ 420 := hsteps ⟨D.step, by omega⟩ hdpos
  refine ⟨hpf, D, hdk, hdv, ?_⟩
  intro hh
  apply hD
  dsimp [t]
  linarith only [hh]

/-- The remaining lower exterior comparisons concern the actual bounded translated donor. -/
def ExteriorDonorCases : Prop :=
  ∀ (U : Ultrafilter ℕ) (F : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U F P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (F n)) →
    exteriorStart ≤ a → a ≤ anchor / 3 → benchmark < P anchor →
    benchmark - a / 2 < P (anchor - 2 * a) →
    ∀ D : DonorGeometry U F a (anchor - 2 * a) (P (anchor - 2 * a)),
      D.step * D.parameter ≤ 4 → D.step ∣ 420 → (a ≤ anchor / 4 → D.residue = 0) → False

/-- The fixed doubled gate reduces the lower exterior strip to the retained donor cases. -/
theorem exteriorDonorBound_of_cases (hdouble : DoubledGate) (h : ExteriorDonorCases) :
    ScaledPrefixBound 420 anchor benchmark exteriorStart (anchor / 3) := by
  apply scaledPrefixBound_of_profiles
  intro U F P a hP hclass _ hal har hex
  obtain ⟨hpf, D, hdk, hdv, hz⟩ := exterior_donor_of_excess hdouble hP hclass hal har hex
  exact h U F P a hP hclass hal har hex hpf D hdk hdv hz

end Erdos361.Row20
