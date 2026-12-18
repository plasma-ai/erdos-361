module

public import Erdos361.UpperBound.Anchors.A15.Statement
public import Erdos361.UpperBound.Anchors.A15.DonorGeometry

import Erdos361.UpperBound.Rows.T6.ShiftedStrip
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The quarter-window donor in the second middle exterior strip -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20

open A15 Shared

/-- The doubled budget gives two identical windows at this cutoff. -/
noncomputable def quarterCutoff (a : ℝ) : ℝ := (1 + a) / 4

/-- The enclosing radius of the shifted threefold shell. -/
noncomputable def quarterShell (a : ℝ) : ℝ := max ((1 - 7 * a) / 12) (anchor - (1 - a) / 3)

/-- The minimum mass of the retained donor under strict prefix excess. -/
noncomputable def quarterDonorFloor (a : ℝ) : ℝ := benchmark - a / 4 - quarterShell a

/-- The affine donor floor is positive throughout the quarter-window strip. -/
theorem quarterDonorFloor_pos {a : ℝ} (hal : 71 / 560 ≤ a) (har : a ≤ 9 / 65) :
    0 < quarterDonorFloor a := by
  dsimp [quarterDonorFloor, quarterShell]
  have h : max ((1 - 7 * a) / 12) (anchor - (1 - a) / 3) < benchmark - a / 4 := by
    apply max_lt
    · norm_num [benchmark]; linarith only [hal]
    · norm_num [anchor, benchmark]; linarith only [har]
  linarith only [h]

/-- The doubled window and the two symmetric strips bound the three physical pieces. -/
theorem quarter_window_bounds (hdouble : DoubledGate) {U : Ultrafilter ℕ}
    {F : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U F P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (F n))
    (hal : 71 / 560 ≤ a) (har : a ≤ 9 / 65) (hex : benchmark < P anchor) :
    P (quarterCutoff a) - P (quarterCutoff a - a) ≤ a / 4 ∧
      P anchor - P (quarterCutoff a) ≤ quarterShell a ∧ P (quarterCutoff a - a) ≤ 1 / 7 - a := by
  let t := quarterCutoff a
  let c : ℝ := (1 - a) / 3
  let H := quarterShell a
  let p := P (t - a)
  have ha : 0 < a := by linarith only [hal]
  have ht : 0 ≤ t := by norm_num [t, quarterCutoff]; linarith only [ha]
  have htS : t ≤ anchor := by norm_num [t, quarterCutoff, anchor]; linarith only [har]
  have htB : 2 * (t + t) ≤ 1 + a := by dsimp [t, quarterCutoff]; linarith
  have ha' : (27 / 1000 : ℝ) ≤ a := by linarith only [hal]
  have hdrop := hdouble U F P a hP hclass hex ha' t t ht htS ht htS htB
  have hZ : P t - p ≤ a / 4 := by unfold windowMass at hdrop; linarith only [hdrop]
  have hcz : c - H ≤ t := by
    have h₀ := le_max_left ((1 - 7 * a) / 12) (anchor - (1 - a) / 3)
    dsimp [c, H, quarterShell, t, quarterCutoff]
    linarith only [h₀]
  have hcS : anchor ≤ c + H := by
    have h₁ := le_max_right ((1 - 7 * a) / 12) (anchor - (1 - a) / 3)
    dsimp [c, H, quarterShell]
    linarith only [h₁]
  have hH₀ : 0 ≤ H := by linarith only [htS, hcz, hcS]
  have hclo : 0 ≤ c - H := by
    dsimp [H, c, quarterShell]
    rw [sub_nonneg]
    apply max_le
    · linarith only [hal]
    · norm_num [anchor]; linarith only [har]
  have hcenter := T6.shiftedCenteredStrip hP ha (h := 3) (j := 1) (by decide) hH₀
    (by simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hclo)
  have hbound : P anchor - P t ≤ H := by
    have h₁ := profile_monotone hP.toIsProfile hcS
    have h₂ := profile_monotone hP.toIsProfile hcz
    norm_num only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hcenter
    linarith only [hcenter, h₁, h₂]
  have hP0 : P a = 0 := profileZeroBelowScale U F P a hP.toIsProfile hP.scale a le_rfl
  have hseven := T6.shiftedCenteredStrip hP ha (h := 7) (j := 0) (ρ := 1 / 7 - a) (by decide)
    (by linarith only [har]) (by norm_num; linarith only [hal])
  have hpUpper : p ≤ 1 / 7 - a := by
    simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat] at hseven
    rw [show (1 / 7 : ℝ) - (1 / 7 - a) = a by ring, hP0, sub_zero] at hseven
    have hh := profile_monotone hP.toIsProfile
      (show t - a ≤ 1 / 7 + (1 / 7 - a) by dsimp [t, quarterCutoff]; linarith only [har])
    linarith only [hseven, hh]
  exact ⟨hZ, hbound, hpUpper⟩

/-- Strict excess selects a positive translated donor with product at most two. -/
theorem quarter_donor_of_excess (hdouble : DoubledGate) {U : Ultrafilter ℕ}
    {F : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U F P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (F n))
    (hal : 71 / 560 ≤ a) (har : a ≤ 9 / 65) (hex : benchmark < P anchor) :
    ∃ D : DonorGeometry U F a (quarterCutoff a - a) (P (quarterCutoff a - a)),
      D.step * D.parameter ≤ 2 ∧ quarterDonorFloor a < P (quarterCutoff a - a) ∧
      benchmark < 1 / 7 - 3 * a / 4 + quarterShell a := by
  let t := quarterCutoff a
  let H := quarterShell a
  let p := P (t - a)
  obtain ⟨hZ, hbound, hpUpper⟩ := quarter_window_bounds hdouble hP hclass hal har hex
  have hneed : benchmark < 1 / 7 - 3 * a / 4 + H := by linarith only [hZ, hbound, hex, hpUpper]
  have hpf : quarterDonorFloor a < p := by
    dsimp [quarterDonorFloor, p, t]
    linarith only [hex, hZ, hbound]
  have hp₀ := quarterDonorFloor_pos hal har
  have htriple : t - 2 * a ≤ 3 * quarterDonorFloor a := by
    have h : max ((1 - 7 * a) / 12) (anchor - (1 - a) / 3) ≤
        benchmark - a / 4 - (t - 2 * a) / 3 := by
      apply max_le
      · norm_num [benchmark, t, quarterCutoff]; linarith only [hal]
      · norm_num [benchmark, anchor, t, quarterCutoff]; linarith only [hal]
    dsimp [quarterDonorFloor, quarterShell]
    linarith only [h]
  have hT : Tendsto (fun n : ℕ => (⌊(t - a) * n⌋₊ : ℝ) / n) U (𝓝 (t - a)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le
      (by dsimp [t, quarterCutoff]; linarith only [har])))
  obtain ⟨D, -⟩ := exists_donorGeometry hP hT (hp₀.trans hpf) (hclass.mono fun _ hn => hn.2)
  refine ⟨D, ?_, hpf, hneed⟩
  by_contra! hprod
  have hprod' : (3 : ℝ) ≤ (D.step : ℝ) * D.parameter := by exact_mod_cast hprod
  have hspan : (D.step : ℝ) * D.parameter * p ≤ D.span := D.packing.1
  have htop : D.span ≤ t - 2 * a := by linarith only [D.packing.2.2]
  linarith only [mul_le_mul_of_nonneg_right hprod' (hp₀.trans hpf).le, hspan, htop, htriple, hpf]

/-- The affine endpoint comparisons on the domain where the first shell estimate
has a strict excess. -/
theorem quarter_unit_checks {a : ℝ} (hal : 71 / 560 ≤ a) (har : a ≤ 9 / 65)
    (hneed : benchmark < 1 / 7 - 3 * a / 4 + quarterShell a) :
    (1 + 7 * a) / 2 - 2 * quarterDonorFloor a < 1 ∧
      (2 + a - 14 * quarterDonorFloor a) / 5 < 1 - 2 * anchor ∧
      1 / 4 - 3 * a / 2 - quarterDonorFloor a / 2 ≤ benchmark := by
  dsimp [quarterDonorFloor, quarterShell] at *
  rcases le_total ((1 - 7 * a) / 12) (anchor - (1 - a) / 3) with h | h
  · rw [max_eq_right h] at hneed ⊢
    norm_num [anchor, benchmark] at h hneed ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [max_eq_left h] at hneed ⊢
    norm_num [anchor, benchmark] at h hneed ⊢
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The additional span condition clips the endpoint checks for the step-two
and parameter-two cases. -/
theorem quarter_two_checks {a : ℝ} (hal : 71 / 560 ≤ a) (_har : a ≤ 9 / 65)
    (hneed : benchmark < 1 / 7 - 3 * a / 4 + quarterShell a)
    (hspan : 2 * quarterDonorFloor a ≤ quarterCutoff a - 2 * a) :
    let p := quarterDonorFloor a
    1 < 7 * a + 12 * p ∧ 1 < 7 * a + 14 * p ∧
      (1 + 5 * a) / 2 - 4 * p < 4 / 5 ∧ 1 - a < 6 * a + 12 * p ∧
      (1 + 3 * a) / 2 - 4 * p < 1 - anchor ∧ 1 < 6 * a + 20 * p ∧
      1 / 3 + 2 * a < 4 * a + 8 * p := by
  dsimp [quarterDonorFloor, quarterShell, quarterCutoff] at *
  rcases le_total ((1 - 7 * a) / 12) (anchor - (1 - a) / 3) with h | h
  · rw [max_eq_right h] at hneed hspan ⊢
    norm_num [anchor, benchmark] at h hneed hspan ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [max_eq_left h] at hneed hspan ⊢
    norm_num [anchor, benchmark] at h hneed hspan ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Erdos361.Row20
