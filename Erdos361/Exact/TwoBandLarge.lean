module

public import Erdos361.UpperBound.General.Windows
import Erdos361.Exact.TwoBandLargeArithmetic
import Erdos361.Exact.TwoBandLargeGaps
import Erdos361.UpperBound.Anchors.A15.DonorGeometry
import Erdos361.UpperBound.Rows.Row20.Exterior
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equality outside the quarter range on the two-sevenths plateau -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row20

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Centered intervals of orders seven and four exclude minima above the quarter range. -/
private theorem two_band_large_outer (hP : StandingProfile U S P a)
    (hm : P (921 / 3080) = 3 / 56) (hp : WindowPairCap P a) (ha : 9 / 65 < a) : False := by
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have ha₀ : 0 < a := by linarith
  by_cases h₁ : a ≤ 4 * (921 / 3080) - 1
  · let t := (1 + a) / 4
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have htop := profile_sub_le hP.toIsProfile (show t ≤ 921 / 3080 by dsimp [t]; linarith)
    have hpair := hp t t ht ht (by dsimp [t]; linarith)
    unfold windowMass at hpair
    have hcut : 3 / 56 ≤ 921 / 3080 - 1 / 4 + P (t - a) := by
      dsimp [t] at *
      linarith
    by_cases h₇ : a ≤ 1 / 7
    · have hd : 0 ≤ 1 / 7 - a := by linarith
      have hdonor := centered_le_radius hP ha₀ (h := 7) (by decide) hd
        (by norm_num) (by norm_num; linarith)
      norm_num at hdonor
      rw [hzero a le_rfl] at hdonor
      have hsmall := profile_monotone hP.toIsProfile
        (show t - a ≤ 1 / 7 + (1 / 7 - a) by dsimp [t]; linarith)
      linarith
    · rw [hzero _ (show t - a ≤ a by dsimp [t]; linarith)] at hcut
      norm_num at hcut
  by_cases h₂ : a ≤ 1 / 5
  · have htop := hp (921 / 3080) (921 / 3080) (by norm_num) (by norm_num) (by linarith)
    unfold windowMass at htop
    rw [hzero _ (show 921 / 3080 - a ≤ a by linarith)] at htop
    linarith
  have has : a ≤ 921 / 3080 := by
    by_contra! h
    rw [hzero _ h.le] at hm
    norm_num at hm
  have hc := centered_le_radius hP ha₀ (h := 4) (ρ := 1 / 20) (by decide) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hc
  rw [hzero (1 / 5) (by linarith)] at hc
  have hsmall := profile_monotone hP.toIsProfile
    (show (921 / 3080 : ℝ) ≤ 3 / 10 by norm_num)
  linarith

/-- Below the quarter range, the doubled pair forces mass in the short prefix.
Its compatible sums force a full first band and a full terminal interval. -/
theorem two_band_large (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (921 / 3080) = 3 / 56) (hp : WindowPairCap P a)
    (hl : 151 / 2310 ≤ a) (hout : a < 3 / 28 ∨ 9 / 65 < a) :
    P (1 / 10) - P (1 / 11) = 1 / 110 ∧ ∀ s : ℝ, s < 921 / 3080 → P s < 3 / 56 := by
  have hb := hout.resolve_right (two_band_large_outer hP hm hp)
  have hpair := hp (921 / 3080) (921 / 3080 - a) (by norm_num) (by linarith) (by linarith)
  unfold windowMass at hpair
  rw [show 921 / 3080 - a - a = 921 / 3080 - 2 * a by linarith] at hpair
  have hpf : 3 / 56 - a / 2 ≤ P (921 / 3080 - 2 * a) := by linarith
  obtain ⟨D, -⟩ := A15.exists_donorGeometry_at_cutoff hP
    (by linarith : 0 ≤ 921 / 3080 - 2 * a) (by linarith) (hS.mono fun _ hn => hn.2)
  have hw : D.span ≤ 921 / 3080 - 3 * a := by linarith only [D.packing.2.2]
  have hgeom := two_band_large_arithmetic hl hb hpf D.positive.1 D.positive.2 hw
    D.packing.1 D.packing.2.1
  obtain ⟨hd, hk, ha₀, ha₁, h10⟩ := hgeom (by
    intro k hk hdiv hd hlo
    have hres : ∀ᶠ n : ℕ in U, (n : ZMod D.step) = ((k + 0 + 0 : ℕ) : ZMod D.step) * D.residue := by
      filter_upwards [hS] with n hn
      change (n : ZMod D.step) = (k : ZMod D.step) * D.residue
      rw [(ZMod.natCast_eq_zero_iff n D.step).mpr (hd.trans hn.1),
        (ZMod.natCast_eq_zero_iff k D.step).mpr hdiv, zero_mul]
    have hns := D.cannot_straddle k 0 0 hk hres
    simp only [Nat.cast_zero, add_zero] at hns
    exact hns.resolve_left hlo.not_ge)
  obtain ⟨hfirst, hlast⟩ := two_band_large_gaps hP D hd hk ha₀ ha₁ hpf h10 hm
  refine ⟨hfirst, fun s hs => ?_⟩
  rcases le_total s (3 / 11) with h | h
  · linarith only [hm, hlast, profile_monotone hP.toIsProfile h]
  · linarith only [hm, hlast, hs, profile_sub_le hP.toIsProfile h]

end Erdos361.Reciprocal
