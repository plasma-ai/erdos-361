module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Rows.Row20.QuarterExterior
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOneRows
import Erdos361.UpperBound.Rows.T6.ShiftedStrip
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The quarter window and the centered strips at equality -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row20 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The doubled window bounds the middle piece. The threefold and
sevenfold strips bound the last and first pieces. -/
theorem two_band_quarter_window (hP : StandingProfile U S P a) (hm : P anchor = benchmark)
    (hp : WindowPairCap P a) (hal : 71 / 560 < a) (har : a ≤ 9 / 65) :
    let t := quarterCutoff a
    P t - P (t - a) ≤ a / 4 ∧ quarterDonorFloor a ≤ P (t - a) ∧ P (t - a) ≤ 1 / 7 - a := by
  let t := quarterCutoff a
  let c : ℝ := (1 - a) / 3
  let H := quarterShell a
  have ha : 0 < a := by linarith
  have ht : 0 ≤ t := by dsimp [t, quarterCutoff]; linarith
  have hpair := hp t t ht ht (by dsimp [t, quarterCutoff]; linarith)
  unfold windowMass at hpair
  have hleft : c - H ≤ t := by
    dsimp [t, quarterCutoff, c, H, quarterShell]
    linarith [le_max_left ((1 - 7 * a) / 12) (anchor - (1 - a) / 3)]
  have hright : anchor ≤ c + H := by
    dsimp [c, H, quarterShell]
    linarith [le_max_right ((1 - 7 * a) / 12) (anchor - (1 - a) / 3)]
  have hH : 0 ≤ H := by
    have : t ≤ anchor := by norm_num [t, quarterCutoff, anchor]; linarith
    linarith
  have hlow : 0 ≤ c - H := by
    dsimp [H, c, quarterShell]
    rw [sub_nonneg]
    apply max_le
    · linarith
    · norm_num [anchor]; linarith
  have h₃ := T6.shiftedCenteredStrip hP ha (h := 3) (j := 1) (by decide) hH
    (by simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hlow)
  norm_num only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h₃
  have hgap : P anchor - P t ≤ H := by
    linarith only [h₃, profile_monotone hP.toIsProfile hright,
      profile_monotone hP.toIsProfile hleft]
  have h₇ := T6.shiftedCenteredStrip hP ha (h := 7) (j := 0) (ρ := 1 / 7 - a) (by decide)
    (by linarith) (by norm_num; linarith)
  simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat] at h₇
  rw [show (1 / 7 : ℝ) - (1 / 7 - a) = a by ring,
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl, sub_zero] at h₇
  have hupper : t - a ≤ 1 / 7 + (1 / 7 - a) := by dsimp [t, quarterCutoff]; linarith
  refine ⟨by linarith only [hpair], ?_, (profile_monotone hP.toIsProfile hupper).trans h₇⟩
  change benchmark - a / 4 - H ≤ P (t - a)
  linarith only [hm, hgap, hpair]

/-- At step one the threefold block reflects twice a member. Its
lower endpoint forces all remaining mass below the reflected cutoff. -/
theorem two_band_quarter_unit {w p : ℝ} (hP : StandingProfile U S P a)
    (hm : P anchor = benchmark) (hal : 71 / 560 < a) (hp : p ≤ 1 / 7 - a)
    (hwin : P (quarterCutoff a) - p ≤ a / 4) (hw : p ≤ w)
    (hc : 3 * a + 2 * w - 2 * p ≤ 1 - 2 * anchor)
    (hcap : 1 / 4 - 3 * a / 2 - p / 2 < benchmark)
    (hfill : ∀ L R : ℝ, 3 * a + 2 * w - 2 * p < L → R < 3 * a + w + 2 * p →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, L * n ≤ z → (z : ℝ) ≤ R * n → z ∈ S n) : False := by
  let b := (1 - (3 * a + w + 2 * p)) / 2
  have hlo : P anchor ≤ P b := Row4.profile_le_of_unitBlock hP hfill (k := 2) (by decide)
    (by norm_num [b]; linarith) (by norm_num; linarith) (by norm_num [anchor])
  rcases le_total b (quarterCutoff a) with h | h
  · have hs := profile_monotone hP.toIsProfile h
    norm_num [benchmark] at hm
    linarith
  · have hs := profile_sub_le hP.toIsProfile h
    dsimp only [b, quarterCutoff] at hs hlo hwin
    linarith

end Erdos361.Reciprocal
