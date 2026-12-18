module

public import Erdos361.UpperBound.Rows.Row25.Top
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 25: the physical rows for High

The windows have common width `a`. At the shared edge `s = 3a`, the third window has zero
mass, so the two closed ranges use the same prefix count.
-/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The mass in a block of windows is at most its available host width. -/
theorem high_block_le_host (hP : StandingProfile U S P a) (ha : 0 ≤ a) {t : ℝ}
    (ht : a ≤ t) (p : ℕ) :
    windowMass P ((p : ℝ) * a) t ≤ min ((p : ℝ) * a) (t - a) := by
  have hp : 0 ≤ (p : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  unfold windowMass
  refine le_min ?_ ?_
  · have hsite := profile_sub_le hP.toIsProfile (show t - (p : ℝ) * a ≤ t by linarith)
    linarith
  · have hsite := profile_sub_le hP.toIsProfile ht
    linarith [profile_nonneg hP.toIsProfile (t - (p : ℝ) * a)]

/-- A group of consecutive windows is one window at period `p a`. The identity also
holds for a group ending below the least member, where the extra windows have zero mass. -/
theorem high_group_eq_window (P : ℝ → ℝ) (s a : ℝ) (i p : ℕ) :
    (∑ j ∈ Finset.range p, windowMass P a (s - ((i + j : ℕ) : ℝ) * a)) =
      windowMass P ((p : ℝ) * a) (s - (i : ℝ) * a) := by
  have hcut (j : ℕ) :
      s - ((i + j : ℕ) : ℝ) * a = (s - (i : ℝ) * a) - (j : ℝ) * a := by
    push_cast
    ring
  simp only [hcut]
  rw [sum_windowMass_range, windowMass]

/-- A fixed inward trim of a block cutoff costs at most the width of the trim. -/
theorem high_block_le_of_trim (hP : StandingProfile U S P a) {t δ C : ℝ} (hδ : 0 ≤ δ)
    (p : ℕ) (hcap : windowMass P ((p : ℝ) * a) (t - δ) ≤ C) :
    windowMass P ((p : ℝ) * a) t ≤ C + δ := by
  have hsite := profile_sub_le hP.toIsProfile (show t - δ ≤ t by linarith)
  have hmono := profile_monotone hP.toIsProfile
    (show t - δ - (p : ℝ) * a ≤ t - (p : ℝ) * a by linarith)
  unfold windowMass at hcap ⊢
  linarith

/-- The High ratio split gives the correct number of windows, including either
description on the shared edge. -/
theorem high_windowCounts {s a : ℝ} (hs : 41 / 180 ≤ s) (ha : s / 4 ≤ a)
    (ha' : a ≤ 1 / 10) :
    (a ≤ s / 3 ∧ 3 * a ≤ s ∧ s ≤ 4 * a) ∨
    (s / 3 ≤ a ∧ 2 * a ≤ s ∧ s ≤ 3 * a) := by
  rcases le_total a (s / 3) with h | h
  · exact Or.inl ⟨h, by linarith, by linarith⟩
  · exact Or.inr ⟨h, by linarith, by linarith⟩

/-- The sum and physical rows shared by the row's ratio certificates. -/
theorem ratio_windowRows (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a) (ha' : a ≤ 1 / 10)
    (hexcess : bound s < P s) {K : ℕ} (hK : (K : ℝ) * a ≤ s)
    (hbottom : s ≤ ((K : ℝ) + 1) * a) :
    let m := fun i : ℕ => windowMass P a (s - (i : ℝ) * a)
    P s = (∑ i ∈ Finset.range K, m i) ∧ m 0 ≤ a / 4 ∧
      (∀ i : ℕ, m (i + 1) ≤ m i) ∧
      ∀ i : ℕ, i < K → m i ≤ min a (s - (i : ℝ) * a - a) := by
  dsimp only
  have ha₀ : 0 < a := by linarith
  have hmono := (windowMassBounds U S P _ a hP.toIsProfile
    (leastPositive_actualPeriod hP ha₀)).1
  refine ⟨windowTelescoping hP s K (by linarith), ?_, ?_, ?_⟩
  · simpa using windowMass_le_quarter hP h4620 hs hs' ha ha' hexcess
  · intro i
    apply hmono
    push_cast
    linarith
  · intro i hi
    have hindex : ((i + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (Nat.succ_le_of_lt hi)
    push_cast at hindex
    have hhost : a ≤ s - (i : ℝ) * a := by
      linarith [mul_le_mul_of_nonneg_right hindex ha₀.le]
    simpa using high_block_le_host hP ha₀.le hhost 1

/-- The physical rows for either of the High window counts. -/
theorem high_windowRows (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : s / 4 ≤ a) (ha' : a ≤ 1 / 10)
    (hexcess : bound s < P s) {K : ℕ} (hK : (K : ℝ) * a ≤ s)
    (hbottom : s ≤ ((K : ℝ) + 1) * a) :
    let m := fun i : ℕ => windowMass P a (s - (i : ℝ) * a)
    P s = (∑ i ∈ Finset.range K, m i) ∧ m 0 ≤ a / 4 ∧
      (∀ i : ℕ, m (i + 1) ≤ m i) ∧
      ∀ i : ℕ, i < K → m i ≤ min a (s - (i : ℝ) * a - a) :=
  ratio_windowRows hP h4620 hs hs' (by linarith) ha' hexcess hK hbottom

end Erdos361.Row25
