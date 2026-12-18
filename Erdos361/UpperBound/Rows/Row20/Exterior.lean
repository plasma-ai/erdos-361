module

public import Erdos361.UpperBound.Rows.Row20.Basic
public import Erdos361.UpperBound.Anchors.A15.Statement
import Erdos361.UpperBound.Shared.Primes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Centered windows at the exterior end of Row 20 -/

@[expose] public section

open Filter

namespace Erdos361.Row20

/-- A centered interval has mass at most its radius if its center is `1/h` and
it contains the least-element scale. This uses the reciprocal strips in `Shared/Primes.lean`. -/
theorem centered_le_radius {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a ρ : ℝ} (hP : StandingProfile U S P a)
    (ha : 0 < a) {h : ℕ} (hh : 2 ≤ h) (hρ : 0 ≤ ρ)
    (hlo : 1 / (h : ℝ) - ρ ≤ a) (hhi : a ≤ 1 / (h : ℝ) + ρ) :
    P (1 / (h : ℝ) + ρ) - P (1 / (h : ℝ) - ρ) ≤ ρ := by
  let c : Fin h → ℝ := fun _ => 1 / h
  let R : Fin h → ℝ := fun _ => ρ
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (h : ℝ) ≠ 0 := by linarith
  have hc : ∑ i, c i = 1 := by simp [c, nsmul_eq_mul, hh0]
  have hR : ∑ i, R i = (h : ℝ) * ρ := by simp [R, nsmul_eq_mul]
  have hperiod := leastPositive_actualPeriod hP ha
  have hcap := Shared.reciprocalStrips U S P a h c R hP hh hc (fun _ => hρ)
    (fun _ => by simpa only [R, hR] using mul_le_mul_of_nonneg_right hh' hρ)
    (fun _ => ⟨fun n => leastPositive (S n), a, hperiod.mem, hperiod.tendsto, hlo, hhi⟩)
  rw [hR] at hcap
  simp only [c, R, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcap
  exact le_of_mul_le_mul_left hcap (by linarith)

/-- The last exterior range, `a ≥ 9/65`, is bounded at the join by the doubled gate,
site packing, and the centered sevenfold and fourfold windows. -/
theorem anchor_exterior_tail (hdouble : A15.DoubledGate) :
    ScaledPrefixBound 420 anchor benchmark (9 / 65) anchor := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha has hex
  have hpair := hdouble U S P a hP hS hex
    (by norm_num [middleStart] at *; linarith)
  have ha0 : 0 < a := by linarith
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hs0 : 0 ≤ anchor := by norm_num [anchor]
  by_cases h₁ : a ≤ 4 * anchor - 1
  · let t : ℝ := (1 + a) / 4
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have hts : t ≤ anchor := by dsimp [t]; linarith
    have htop := Shared.profile_sub_le hP.toIsProfile hts
    have htopPair := hpair t t ht0 hts ht0 hts (by dsimp [t]; linarith)
    unfold windowMass at htopPair
    have hcut : P anchor ≤ anchor - 1 / 4 + P (t - a) := by dsimp [t] at *; linarith
    by_cases h₇ : a ≤ 1 / 7
    · have hd : 0 ≤ 1 / 7 - a := by linarith
      have hdonor := centered_le_radius hP ha0 (h := 7) (by decide) hd
        (by norm_num) (by norm_num; linarith)
      norm_num at hdonor
      rw [hzero a le_rfl] at hdonor
      have hsmall := Shared.profile_monotone hP.toIsProfile
        (show t - a ≤ 1 / 7 + (1 / 7 - a) by dsimp [t]; linarith)
      norm_num [anchor, benchmark] at hcut hex
      linarith
    · have hd : t - a ≤ a := by dsimp [t]; linarith
      rw [hzero _ hd] at hcut
      norm_num [anchor, benchmark] at hcut hex
      linarith
  · by_cases h₂ : a ≤ 4 * benchmark
    · have htop := hpair anchor anchor hs0 le_rfl hs0 le_rfl (by linarith)
      have hbelow : anchor - a ≤ a := by norm_num [anchor] at h₁ ⊢; linarith
      unfold windowMass at htop
      rw [hzero _ hbelow] at htop
      linarith
    · have hbelow : 1 / 4 - benchmark ≤ a := by norm_num [benchmark] at *; linarith
      have habove : a ≤ 1 / 4 + benchmark := has.trans (by norm_num [anchor, benchmark])
      have hc := centered_le_radius hP ha0 (h := 4) (ρ := benchmark) (by decide)
        (by norm_num [benchmark]) (by simpa using hbelow) (by simpa using habove)
      norm_num at hc
      rw [hzero _ hbelow] at hc
      have hsmall := Shared.profile_monotone hP.toIsProfile
        (show anchor ≤ 1 / 4 + benchmark by norm_num [anchor, benchmark])
      linarith

/-- If the minimum scale exceeds the cutoff minus the target mass, site packing proves
the bound with no divisibility condition. -/
theorem scaled_of_site_bound {d : ℕ} {s v aLo aHi : ℝ} (hv : 0 ≤ v) (hlo : s - v ≤ aLo) :
    ScaledPrefixBound d s v aLo aHi := by
  apply Shared.scaledPrefixBound_of_profiles
  intro _ _ P a hP _ _ ha _ hex
  by_cases hsa : s ≤ a
  · rw [Shared.profileZeroBelowScale _ _ _ _ hP.toIsProfile hP.scale s hsa] at hex
    linarith
  · have h := Shared.profile_sub_le hP.toIsProfile (le_of_not_ge hsa)
    rw [Shared.profileZeroBelowScale _ _ _ _ hP.toIsProfile hP.scale a le_rfl] at h
    linarith

end Erdos361.Row20
