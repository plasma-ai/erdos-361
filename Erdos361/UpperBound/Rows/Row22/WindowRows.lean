module

public import Erdos361.UpperBound.Rows.Row22.HalfWord
public import Erdos361.UpperBound.Rows.Row22.WindowCosts
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row22.PrimeReceiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical shell, remainder and block rows of the window cells -/

@[expose] public section

open Filter

namespace Erdos361.Row22

open Shared

/-- The shell is the part of the prefix between the offset and the cutoff. -/
noncomputable def windowShell (P : ℝ → ℝ) (s τ : ℝ) : ℝ := P (max s τ) - P τ

/-- The shell is nonnegative and is bounded by the length of its interval. -/
theorem windowShell_bounds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s τ : ℝ} (hP : StandingProfile U S P a) :
    0 ≤ windowShell P s τ ∧ windowShell P s τ ≤ max 0 (s - τ) := by
  refine ⟨sub_nonneg.mpr (profile_monotone hP.toIsProfile (le_max_right _ _)), ?_⟩
  unfold windowShell
  rcases le_total s τ with h | h
  · rw [max_eq_right h, sub_self]
    exact le_max_left _ _
  · rw [max_eq_left h]
    exact (profile_sub_le hP.toIsProfile h).trans (le_max_right _ _)

/-- When the offset reaches the bottom of the cutoff window, that window contains the shell. -/
theorem windowShell_le_windowMass {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s τ : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a) (hτ : s - a ≤ τ) :
    windowShell P s τ ≤ windowMass P a s := by
  unfold windowShell windowMass
  rcases le_total s τ with h | h
  · rw [max_eq_right h, sub_self]
    exact sub_nonneg.mpr (profile_monotone hP.toIsProfile (by linarith))
  · rw [max_eq_left h]
    exact sub_le_sub_left (profile_monotone hP.toIsProfile hτ) _

/-- The shell, K windows and the prefix below the last window cover the cutoff. -/
theorem profile_le_windowTotal {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s τ : ℝ} (hP : StandingProfile U S P a) (K : ℕ) :
    P s ≤ windowShell P s τ + P (τ - (K : ℝ) * a) +
      ∑ i ∈ Finset.range K, windowMass P a (τ - (i : ℝ) * a) := by
  rw [sum_windowMass_range, windowShell]
  linarith only [profile_monotone hP.toIsProfile (le_max_left s τ)]

/-- The residual prefix and the windows from index k telescope to the height at k. -/
theorem windowPrefix_eq (P : ℝ → ℝ) (a τ : ℝ) {k K : ℕ} (hk : k ≤ K) :
    P (τ - (K : ℝ) * a) +
      (∑ i ∈ Finset.range (K - k), windowMass P a (τ - ((k + i : ℕ) : ℝ) * a)) =
      P (τ - (k : ℝ) * a) := by
  have hterm (i : ℕ) : τ - ((k + i : ℕ) : ℝ) * a = (τ - (k : ℝ) * a) - (i : ℝ) * a := by
    push_cast
    ring
  simp only [hterm, sum_windowMass_range, Nat.cast_sub hk]
  rw [show τ - (k : ℝ) * a - ((K : ℝ) - k) * a = τ - (K : ℝ) * a by ring]
  ring

/-- A prefix at height t loses the interval below the least positive element. -/
theorem windowPrefix_le_site {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a) :
    P t ≤ max 0 (t - a) := by
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  rcases le_total t a with h | h
  · rw [hz t h]
    exact le_max_left _ _
  · have hp := profile_sub_le hP.toIsProfile h
    rw [hz a le_rfl, sub_zero] at hp
    exact hp.trans (le_max_right _ _)

/-- The ordinary two-slot budget bounds an individual window by half its period. -/
theorem window_le_half {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y t : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hy : IsActualPeriod U S y Y) (hbud : 2 * t ≤ 1 + Y) : windowMass P Y t ≤ Y / 2 := by
  by_cases ht : 0 ≤ t
  · have h := twoSlots U S P a y Y hP hy t t ht ht (by linarith)
    linarith
  · unfold windowMass
    rw [profile_of_nonpos hP.toIsProfile (le_of_not_ge ht),
      profile_of_nonpos hP.toIsProfile (by linarith [hy.pos]), sub_self]
    linarith [hy.pos]

/-- The moving truncated cap applies to a block of k consecutive minimum periods. -/
theorem windowBlock_pair_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C lo u v : ℝ} (k : ℕ) (hk : 0 < k)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha : 0 < a) (hex : (4 * s - 3 / 5) / 11 < P s)
    (hcell : (C, lo) ∈ T7.rampCells ∨ (C = 5 / 12 ∧ lo = 0)) (hlo : lo ≤ a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hbud : 2 * (u + v) ≤ 1 + k * a)
    (htail : u + v - 3 * ((k : ℝ) * a) / 2 ≤ C) :
    (∑ i ∈ Finset.range k, windowMass P a (u - (i : ℝ) * a)) +
      (∑ i ∈ Finset.range k, windowMass P a (v - (i : ℝ) * a)) ≤ (k : ℝ) * a / 2 := by
  have hy := leastPositive_actualPeriod hP ha
  have hper : IsActualPeriod U S (fun n => k * leastPositive (S n)) ((k : ℝ) * a) :=
    ⟨hy.mem.mono fun n hn => by simpa [nsmul_eq_mul] using (S n).nsmul_mem hn k,
      by simpa only [Nat.cast_mul, mul_div_assoc] using hy.tendsto.const_mul (k : ℝ),
      mul_pos (Nat.cast_pos.mpr hk) ha⟩
  rw [sum_windowMass_range, sum_windowMass_range]
  exact capRamp U S P a s C lo _ _ hP hclass hs₁ hs₂ hex hcell hlo hper u v hu hv hbud htail

/-- The top of window i at offset τ. -/
noncomputable def windowHeight (τ a : ℝ) (i : ℕ) : ℝ := τ - (i : ℝ) * a

@[simp]
theorem windowHeight_zero (τ a : ℝ) : windowHeight τ a 0 = τ := by
  simp [windowHeight]

theorem windowHeight_add (τ a : ℝ) (i k : ℕ) :
    windowHeight τ a (i + k) = windowHeight τ a i - (k : ℝ) * a := by
  unfold windowHeight
  push_cast
  ring

theorem windowHeight_antitone {τ a : ℝ} (ha : 0 ≤ a) : Antitone (windowHeight τ a) := by
  intro i j hij
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) ha) _

/-- The mass of k consecutive windows is the difference of their endpoint prefixes. -/
theorem windowHeight_mass (P : ℝ → ℝ) (τ a : ℝ) (i k : ℕ) :
    windowMass P ((k : ℝ) * a) (windowHeight τ a i) =
      P (windowHeight τ a i) - P (windowHeight τ a (i + k)) := by
  rw [windowHeight_add, windowMass]

theorem windowHeight_single (P : ℝ → ℝ) (τ a : ℝ) (i : ℕ) :
    windowMass P a (windowHeight τ a i) =
      P (windowHeight τ a i) - P (windowHeight τ a (i + 1)) := by
  simpa only [Nat.cast_one, one_mul] using windowHeight_mass P τ a i 1

/-- An earlier window in the same stack contains no more mass than the next one. -/
theorem windowHeight_mono {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a τ : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (i : ℕ) :
    P (windowHeight τ a (i + 1)) - P (windowHeight τ a (i + 2)) ≤
      P (windowHeight τ a i) - P (windowHeight τ a (i + 1)) := by
  have h := (windowMassBounds U S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha)).1
    (windowHeight_antitone ha.le (show i ≤ i + 1 by omega) :
      windowHeight τ a (i + 1) ≤ windowHeight τ a i)
  simpa only [windowHeight_single] using h

/-- Express the truncated cap for two blocks as four prefix values. -/
theorem windowBlock_prefix_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C lo τ : ℝ} (k i j : ℕ) (hk : 0 < k)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha : 0 < a) (hex : (4 * s - 3 / 5) / 11 < P s)
    (hcell : (C, lo) ∈ T7.rampCells ∨ (C = 5 / 12 ∧ lo = 0)) (hlo : lo ≤ a)
    (hi : 0 ≤ windowHeight τ a i) (hj : 0 ≤ windowHeight τ a j)
    (hbud : 2 * (windowHeight τ a i + windowHeight τ a j) ≤ 1 + (k : ℝ) * a)
    (htail : windowHeight τ a i + windowHeight τ a j - 3 * ((k : ℝ) * a) / 2 ≤ C) :
    (P (windowHeight τ a i) - P (windowHeight τ a (i + k))) +
      (P (windowHeight τ a j) - P (windowHeight τ a (j + k))) ≤ ((k : ℝ) / 2) * a := by
  have h := windowBlock_pair_le k hk hP hclass hs₁ hs₂ ha hex hcell hlo hi hj hbud htail
  rw [show (k : ℝ) * a / 2 = ((k : ℝ) / 2) * a by ring] at h
  simpa only [sum_windowMass_range, windowHeight_add] using h

/-- Adding the shell to the prefix below the offset covers the cutoff. -/
theorem profile_le_windowShell_add {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s τ : ℝ} (hP : StandingProfile U S P a) :
    P s ≤ windowShell P s τ + P (windowHeight τ a 0) := by
  rw [windowHeight_zero, windowShell, sub_add_cancel]
  exact profile_monotone hP.toIsProfile (le_max_left _ _)

end Erdos361.Row22
