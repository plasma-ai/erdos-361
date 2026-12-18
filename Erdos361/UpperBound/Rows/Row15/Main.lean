module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.Row15Cells.Cover
import Erdos361.UpperBound.Anchors.A9.Anchor
import Erdos361.UpperBound.Rows.Row15.CellApplications
import Erdos361.UpperBound.Rows.Row15.Exterior
import Erdos361.UpperBound.Rows.Row15.Rate
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The order-seven ramp on the first lower-fifths row -/

@[expose] public section

open Filter

namespace Erdos361.Row15

open Erdos361.Certificates.Row15Cells

/-- Under strict excess at the actual cutoff, the remaining exceptional window
would produce the order-seven physical bound, a contradiction. -/
private theorem pureWindows_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 < a)
    (hs₀ : 5 / 24 ≤ s) (hs₁ : s ≤ 37 / 150) (hex : (2 * s - 1 / 6) / 7 < P s) :
    PureWindows P a := by
  intro h hh₄ hh₂₀ t ht hbudget
  simpa only [Row15.rho, Erdos361.Certificates.Row15Cells.rho, mul_comm] using
    window_le_rate hP hS ha hs₀ hs₁ hex ht hh₄ hh₂₀ hbudget

/-- The four consecutive cutoff slabs cover the part of Row 15 above A9. -/
private theorem exists_slab {s : ℝ} (hs₀ : 5 / 24 ≤ s) (hs₁ : s ≤ 37 / 150) :
    ∃ i : Fin 4, lower i ≤ s ∧ s ≤ upper i := by
  by_cases h₀ : s ≤ 31 / 144
  · refine ⟨0, ?_, ?_⟩ <;> norm_num [lower, upper, lowerQ, upperQ, Certificates.NQ.val,
      Certificates.NQ.den] <;> linarith
  by_cases h₁ : s ≤ 2 / 9
  · refine ⟨1, ?_, ?_⟩ <;> norm_num [lower, upper, lowerQ, upperQ, Certificates.NQ.val,
      Certificates.NQ.den] <;> linarith
  by_cases h₂ : s ≤ 7 / 30
  · refine ⟨2, ?_, ?_⟩ <;> norm_num [lower, upper, lowerQ, upperQ, Certificates.NQ.val,
      Certificates.NQ.den] <;> linarith
  refine ⟨3, ?_, ?_⟩ <;> norm_num [lower, upper, lowerQ, upperQ, Certificates.NQ.val,
    Certificates.NQ.den] <;> linarith

/-- Row 15's bound holds over its entire cutoff interval and at every minimum scale. -/
theorem scaled_all {s : ℝ} (hs₀ : 1 / 5 ≤ s) (hs₁ : s ≤ 37 / 150) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) 0 s := by
  by_cases hsA : s ≤ 5 / 24
  · exact anchorA9 (by linarith) hsA
  have hs' : 5 / 24 ≤ s := le_of_lt (lt_of_not_ge hsA)
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS ha _ has hex
  obtain ⟨i, hL, hU⟩ := exists_slab hs' hs₁
  have hbench : ramp (lower i) ≤ (2 * s - 1 / 6) / 7 := by unfold ramp; linarith
  have htop := Shared.profile_monotone hP.toIsProfile hU
  by_cases hsmall : a ≤ s - 1 / 6
  · exact hex.not_ge ((small_minimum_scaled hs' hs₁).profile_le hP hS ha hsmall)
  by_cases hlarge : 1 / 5 - ramp (lower i) ≤ a
  · have ha' : 1 / 5 - (2 * s - 1 / 6) / 7 ≤ a := by linarith
    exact hex.not_ge ((large_minimum_scaled hs' hs₁).profile_le hP hS ha' has)
  have ha' : 0 < a := by linarith only [hsmall, hs']
  have hcaps := pureWindows_of_excess hP hS ha' hs' hs₁ hex
  have hcells := slab_cover i (a := a) (by linarith only [hsmall, hL])
    (le_of_lt (lt_of_not_ge hlarge))
  have hM : ramp (lower i) < P (upper i) := hbench.trans_lt (hex.trans_le htop)
  rcases hcells with hwindow | hdonor
  · exact hM.not_ge (profile_le_oneWindow hP ha' (by linarith) hcaps hwindow)
  · exact hM.not_ge (profile_le_donorCell hP ha' (hS.mono fun _ hn => hn.1) hcaps hdonor)

end Erdos361.Row15

namespace Erdos361

/-- The order-seven ramp gives Row 15 of the middle upper-bound table. -/
theorem row15_holds : (⟨60, 1 / 5, 37 / 150, 2 / 7, -1 / 42⟩ : MiddleRow).Holds := by
  intro s hs₀ hs₁
  norm_num at hs₀ hs₁ ⊢
  have h := (Row15.scaled_all hs₀ hs₁).middleThreshold le_rfl le_rfl
    (by linarith) (by linarith) (by linarith)
  convert h using 1
  ring

end Erdos361
