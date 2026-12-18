module

public import Erdos361.Certificates.T4Generator.Sound
public import Erdos361.UpperBound.Shared.Scaled

import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Soundness of the row 19 generator runs

A generator run at cutoff `v` and benchmark `B` covers a range of minimum scales by cells
`[l, r]`. In a cell, the `m` windows of length `a` below `v` carry masses `z_q`; the cell's
base rows and branch hypotheses (`RunRows`) bound their total by `B`, and the windows reach
the minimum scale, so `P v ≤ B`. The rows themselves are the generator's physical lemmas, one
family at a time. -/

@[expose] public section

open Filter

namespace Erdos361.Row19

open Erdos361.Certificates Erdos361.Certificates.T4Generator

/-- The masses of the windows of length `a` that descend from the cutoff `v`. -/
noncomputable def generatorWindows (P : ℝ → ℝ) (a v : ℝ) (q : ℕ) : ℝ :=
  windowMass P a (v - (q : ℝ) * a)

/-- The rows of one cell at a profile: the base rows hold, and every split and donor leaf of
the tree holds its branch hypothesis. -/
def CellRows (P : ℝ → ℝ) (a v B : ℝ) (c : Cell) : Prop :=
  (∀ b ∈ c.base, b.row.Holds c.size (generatorWindows P a v)) ∧
    c.tree.Covered c.size (generatorWindows P a v) B c.rows

/-- **The generator rows of a run.** Under an excess over the benchmark at the cutoff, every
cell whose scale interval contains the minimum scale satisfies its rows. -/
def RunRows (r : Run) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      (r.benchmark.val : ℝ) < P r.cutoff.val → ∀ c ∈ r.cells,
        (c.lo.val : ℝ) ≤ a → a ≤ c.hi.val → CellRows P a r.cutoff.val r.benchmark.val c

/-- A checked cell of a run whose rows hold bounds the profile at the
run's cutoff by its benchmark on the cell's scale interval. -/
theorem scaled_of_cell {r : Run} (hr : runOK r = true) (hrows : RunRows r) {c : Cell}
    (hc : c ∈ r.cells) : ScaledPrefixBound 420 r.cutoff.val r.benchmark.val c.lo.val c.hi.val := by
  simp only [runOK, Bool.and_eq_true, List.all_eq_true] at hr
  have hok := hr.1.1 c hc
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ hclo hchi hex
  obtain ⟨hbase, hcov⟩ := hrows U S P a hP hS hex c hc hclo hchi
  have hlo : (0 : ℝ) ≤ c.lo.val := by exact_mod_cast NQ.val_nonneg _
  have ha : 0 ≤ a := hlo.trans hclo
  have hz (q : ℕ) : 0 ≤ generatorWindows P a r.cutoff.val q :=
    sub_nonneg.mpr (Shared.profile_monotone hP.toIsProfile (sub_le_self _ ha))
  have hsum := cell_sound hok hz hbase hcov
  have hreach := cutoff_le_size hok
  have hbottom : (r.cutoff.val : ℝ) - (c.size : ℝ) * a ≤ a := by
    have hscale := mul_le_mul_of_nonneg_left hclo (show (0 : ℝ) ≤ (c.size + 1 : ℕ) by positivity)
    push_cast at hreach hscale
    linarith
  have htel := windowTelescoping hP _ c.size hbottom
  simp only [generatorWindows] at hsum
  linarith

/-- A checked run whose rows hold bounds the profile at its cutoff by its benchmark
throughout its scale range. -/
theorem scaled_of_run {r : Run} (hr : runOK r = true) (hrows : RunRows r) :
    ScaledPrefixBound 420 r.cutoff.val r.benchmark.val r.low.val r.high.val := by
  have hr' := hr
  simp only [runOK, Bool.and_eq_true] at hr'
  apply ScaledPrefixBound.of_cover
  intro a halo hahi
  obtain ⟨c, hc, hclo, hchi⟩ := chainOK_sound hahi r.cells r.low halo
    (by exact_mod_cast (NQ.lt_iff _ _).mp hr'.2) hr'.1.2
  exact ⟨_, _, hclo, hchi, scaled_of_cell hr hrows hc⟩

end Erdos361.Row19
