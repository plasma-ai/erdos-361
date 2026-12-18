module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row17.MediumUpperBand
import Erdos361.UpperBound.Rows.Row17.MediumUpperOuter
import Erdos361.UpperBound.Rows.Row17.MediumUpperProfiles
import Erdos361.Certificates.Row17MediumUpper.GeometryCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Upper middle minimum scales of Row 17 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row17

open Shared
open Certificates (NQ)
open Certificates.Row17MediumUpper

private theorem flat_closed_interval {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) {lo hi : ℝ} (hlt : lo < hi)
    (hgap : ∀ z w : ℝ, lo < z → z < hi → lo < w → w < hi → P z = P w) : P hi = P lo := by
  apply le_antisymm _ (profile_monotone hP hlt.le)
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := min (ε / 2) ((hi - lo) / 3)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hη₁ : η ≤ ε / 2 := min_le_left _ _
  have hη₂ : η ≤ (hi - lo) / 3 := min_le_right _ _
  have hflat := hgap (lo + η) (hi - η) (by linarith) (by linarith) (by linarith) (by linarith)
  have hlo := profile_sub_le hP (show lo ≤ lo + η by linarith)
  have hhi := profile_sub_le hP (show hi - η ≤ hi by linarith)
  linarith

/-- The smaller upper-band minimum scales satisfy the Row 17 benchmark. -/
theorem medium_upper {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (hlo : 3 / 8 ≤ s) (hhi : s ≤ 2 / 5)
    (ha₀ : 1 / 10 ≤ a) (ha₁ : a ≤ 1 / 8) : P s ≤ (3 * s - 1 / 2) / 7 := by
  change P s ≤ benchmark s
  let τ := min s (trim a)
  let v₀ := windowMass P a τ
  let v₁ := windowMass P a (τ - a)
  let v₂ := windowMass P a (τ - 2 * a)
  have hRect : Rectangle s a := ⟨hlo, hhi, ha₀, ha₁⟩
  have hBud : WindowBudgets a τ := window_budgets hRect
  have ht : τ ≤ s := min_le_left _ _
  have ht' : τ ≤ trim a := min_le_right _ _
  have ha : 0 < a := by linarith
  have hτ₀ : 3 * a ≤ τ := hBud.bottom_nonneg
  have hτ : 0 ≤ τ := by linarith
  have hpad : 4 * (τ - a) ≤ 1 + a := by linarith [hBud.doubled]
  have hmix : 3 * τ < 1 + 2 * a := by unfold trim at ht'; linarith
  obtain ⟨D⟩ := exists_mediumCutoffs hP ha hτ₀ (by linarith) hpad hmix
  have hshort : max 0 (τ - (1 + a) / 3) ≤ (1 / 4) * a := by
    exact max_le (by positivity) (by linarith [hBud.shorten])
  have hrest : max 0 (τ - 3 * a) ≤ 3 * a / 4 :=
    max_le (by positivity) hBud.bottom_le
  have hOuter : v₀ + v₂ ≤ a / 2 := D.upper_outer_cap hP h60 hrest hshort
  have hPbot (x : ℝ) (hx : x ≤ a) : P x = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale x hx
  have hzero : P ((τ - 2 * a) - a) = 0 := hPbot _ (by linarith [hBud.bottom_le])
  have hV : v₀ + v₁ + v₂ = P τ := by
    dsimp [v₀, v₁, v₂, windowMass]
    rw [show (τ - a) - a = τ - 2 * a by ring, hzero]
    ring
  have hClip : P s - P τ ≤ s - τ := profile_sub_le hP.toIsProfile ht
  have h₂a : 0 ≤ τ - 2 * a := by linarith
  rcases D.upper_middle_cap hP h60 with hBands | hQuarter
  · have hW₁ := hBands (τ - 2 * a) (τ - a) h₂a (by linarith) le_rfl
    have hmid : v₁ ≤ (2 / 7) * a := by
      dsimp [v₁, windowMass]
      rw [show (τ - a) - a = τ - 2 * a by ring]
      linarith
    by_cases hUntrim : s ≤ trim a
    · have hτs : τ = s := min_eq_left hUntrim
      have hMid : v₁ ≤ middleRate false * a := by
        norm_num [middleRate, middleRateQ, NQ.val, NQ.ofFrac, NQ.den]
        exact hmid
      have hMixed := D.upper_mixed_cap hP h60 hshort false hMid
      norm_num [mixedRate, mixedRateQ, NQ.val, NQ.ofFrac, NQ.den] at hMixed
      have hBottom := hBands a (τ - 2 * a) ha.le (by linarith) (by linarith)
      have hv₂ : v₂ ≤ (2 / 7) * (τ - 3 * a) := by
        dsimp [v₂, windowMass]
        rw [hzero]
        rw [hPbot a le_rfl, sub_zero] at hBottom
        linarith
      rw [hτs] at hV hv₂
      linarith [untrimmed_fixed hRect hUntrim]
    · have hTrim : trim a ≤ s := le_of_not_ge hUntrim
      have hτeq : τ = trim a := min_eq_right hTrim
      have hUpper : P τ ≤ 11 * a / 14 := by linarith
      by_cases hk : shellExcess s a ≤ 0
      · unfold shellExcess at hk
        linarith
      · by_contra! hmass
        have hk' : 0 < shellExcess s a := lt_of_not_ge hk
        have hShell : s - τ - shellExcess s a < P s - P τ := by
          unfold shellExcess
          linarith
        have ⟨hl, hh, horder, hcost⟩ := shell_gates hRect hTrim hk'.le
        have hI : shellLower s a < shellUpper s a := by linarith
        have hflat := (upper_shell_excluded hP hτ ht hShell).2
        rw [hτeq] at hflat
        have hIflat : P (shellUpper s a) = P (shellLower s a) :=
          flat_closed_interval hP.toIsProfile hI hflat
        have hLeft := hBands (τ - 2 * a) (shellLower s a) h₂a
          (by linarith) (by linarith)
        have hRight := hBands (shellUpper s a) (τ - a) (by linarith)
          (by linarith) le_rfl
        have hDef : v₁ ≤ (2 / 7) * (a - (shellUpper s a - shellLower s a)) := by
          dsimp [v₁, windowMass]
          rw [show (τ - a) - a = τ - 2 * a by ring]
          linarith
        unfold shellExcess at hcost
        linarith
  · have hBand : P τ ≤ 3 * a / 4 := by linarith
    rcases le_total (trim a) s with hTrim | hUntrim
    · have hτeq : τ = trim a := min_eq_right hTrim
      linarith [trimmed_growing hRect hTrim]
    · have hτeq : τ = s := min_eq_left hUntrim
      by_cases hclose : 3 * a / 4 ≤ benchmark s
      · linarith
      · have hMid : v₁ ≤ middleRate true * a := by
          norm_num [middleRate, middleRateQ, NQ.val, NQ.ofFrac, NQ.den]
          linarith
        have hMixed := D.upper_mixed_cap hP h60 hshort true hMid
        norm_num [mixedRate, mixedRateQ, NQ.val, NQ.ofFrac, NQ.den] at hMixed
        have hDon := centered_eightfold hP (lo := a) (hi := s - 2 * a) (by linarith)
        have hv₂ : v₂ ≤ max (1 / 8 - a) (s - 2 * a - 1 / 8) := by
          dsimp [v₂, windowMass]
          rw [hzero, hτeq, sub_zero]
          rwa [hPbot a le_rfl, sub_zero] at hDon
        linarith [centered_donor_gate hRect hUntrim (le_of_not_ge hclose)]

/-- The scale-restricted Row 17 upper-medium bound, on the upper cutoff band. -/
theorem medium_upper_scaled {s : ℝ} (hlo : 3 / 8 ≤ s) (hhi : s ≤ 2 / 5) :
    ScaledPrefixBound 60 s ((3 * s - 1 / 2) / 7) (1 / 10) (1 / 8) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha₀ ha₁ hexcess
  exact hexcess.not_ge (medium_upper hP (hS.mono fun _ hn => hn.1) hlo hhi ha₀ ha₁)

end Erdos361.Row17
