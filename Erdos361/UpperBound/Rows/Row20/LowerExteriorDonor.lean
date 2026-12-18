module

public import Erdos361.UpperBound.Rows.Row20.ExteriorDonor
public import Erdos361.UpperBound.Anchors.A15.DoubledGate

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The compatible donor words in the lower exterior strip -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20

open A15 Shared

/-- Fixed compatible arities eliminate all nonunit donors. Consecutive arities
10, 11, and 12 confine the unit case and bound its tenth-word right endpoint. -/
theorem lower_exterior_unit_donor {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ}
    {a p : ℝ} (D : DonorGeometry U F a (anchor - 2 * a) p)
    (hclass : ∀ᶠ n in U, 420 ∣ n) (hal : exteriorStart ≤ a) (har : a ≤ anchor / 3)
    (hpf : benchmark - a / 2 < p) (hprod : D.step * D.parameter ≤ 4) (hdv : D.step ∣ 420) :
    D.step = 1 ∧ D.parameter = 1 ∧ 33 / 364 ≤ a ∧ a ≤ 13 / 140 ∧
      10 * a + 8 * D.span + 2 * p ≤ 1 := by
  let w := D.span
  let d := D.step
  let k := D.parameter
  change d * k ≤ 4 at hprod
  have hd : 0 < d := D.positive.1
  have hk : 0 < k := D.positive.2
  have hd₄ := (Nat.le_mul_of_pos_right d hk).trans hprod
  have hk₄ := (Nat.le_mul_of_pos_left k hd).trans hprod
  have htypes : (d = 1 ∧ k = 1) ∨ (d = 1 ∧ k = 2) ∨ (d = 2 ∧ k = 1) ∨
      (d = 1 ∧ k = 3) ∨ (d = 3 ∧ k = 1) ∨ (d = 1 ∧ k = 4) ∨
      (d = 2 ∧ k = 2) ∨ (d = 4 ∧ k = 1) := by
    interval_cases d <;> interval_cases k <;> omega
  have hspan {d' k' : ℕ} (hd' : d = d') (hk' : k = k') : (d' : ℝ) * k' * p ≤ w := by
    have h : (d : ℝ) * k * p ≤ w := D.packing.1
    rwa [hd', hk'] at h
  have hcmp (h : ℕ) {d' k' : ℕ} (hd' : d = d') (hk' : k = k') (hh : 2 * k' ≤ h)
      (hdiv : d' ∣ h) :
      (1 ≤ (h : ℝ) * a + 2 * k' * w - (k' : ℝ) * (k' + 1) * d' * p) ∨
      ((h : ℝ) * a + ((h : ℝ) - 2 * k') * w + (k' : ℝ) * (k' + 1) * d' * p ≤ 1) := by
    have hh' : 2 * D.parameter ≤ h := by rwa [show D.parameter = k' from hk']
    have hdiv' : d ∣ h := hd'.symm ▸ hdiv
    have hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = ((h + 0 + 0 : ℕ) : ZMod d) * D.residue := by
      filter_upwards [hclass] with n hn
      change (n : ZMod d) = (h : ZMod d) * D.residue
      rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdv.trans hn),
        (ZMod.natCast_eq_zero_iff h d).mpr hdiv', zero_mul]
    have hns := D.cannot_straddle h 0 0 hh' hres
    change (1 ≤ _ * a + _ * w - (k : ℝ) * (k + 1) * d * p) ∨
      (_ * a + _ * w + (k : ℝ) * (k + 1) * d * p ≤ 1) at hns
    simpa only [hd', hk', show D.parameter = k' from hk', Nat.cast_zero, add_zero] using hns
  have htop : w ≤ anchor - 3 * a := by linarith only [D.packing.2.2]
  norm_num [anchor, benchmark, exteriorStart] at hal har hpf htop
  rcases htypes with hd'k' | hd'k' | hd'k' | hd'k' | hd'k' | hd'k' | hd'k' | hd'k'
  all_goals obtain ⟨hd', hk'⟩ := hd'k'
  · have hw := hspan hd' hk'
    have h10 := hcmp 10 hd' hk' (by decide) (by decide)
    have h11 := hcmp 11 hd' hk' (by decide) (by decide)
    have h12 := hcmp 12 hd' hk' (by decide) (by decide)
    norm_num at hw h10 h11 h12
    have hL10 : 10 * a + 2 * w - 2 * p < 1 := by linarith only [htop, hpf, har]
    have hU10 := h10.resolve_left hL10.not_ge
    have hUpper : a ≤ 13 / 140 := by linarith only [hw, hU10, hpf]
    have hLower : 33 / 364 ≤ a := by
      by_contra! hbelow
      by_cases hsplit : a ≤ 23 / 308
      · have hL11 : 11 * a + 2 * w - 2 * p < 1 := by linarith only [htop, hpf, hsplit]
        have hU11 := h11.resolve_left hL11.not_ge
        have hL12 : 12 * a + 2 * w - 2 * p < 1 := by linarith only [hU11, hpf, hsplit]
        exact (by linarith only [h12.resolve_left hL12.not_ge, hw, hpf, hal] : False)
      · have hL11 : 11 * a + 2 * w - 2 * p < 1 := by linarith only [hU10, hpf, hbelow]
        exact (by linarith only [h11.resolve_left hL11.not_ge, hw, hpf, hsplit] : False)
    exact ⟨hd', hk', hLower, hUpper, hU10⟩
  · have hw := hspan hd' hk'
    have h10 := hcmp 10 hd' hk' (by decide) (by decide)
    norm_num at hw h10
    exfalso
    rcases h10 with h | h <;> linarith only [h, hw, htop, hpf, hal, har]
  · have hw := hspan hd' hk'
    have h10 := hcmp 10 hd' hk' (by decide) (by decide)
    norm_num at hw h10
    exfalso
    rcases h10 with h | h <;> linarith only [h, hw, htop, hpf, hal, har]
  · have hw := hspan hd' hk'
    exfalso
    by_cases hsplit : a ≤ 1 / 12
    · have h9 := hcmp 9 hd' hk' (by decide) (by decide)
      norm_num at hw h9
      rcases h9 with h | h <;> linarith only [h, hw, htop, hpf, hal, hsplit]
    · have h10 := hcmp 10 hd' hk' (by decide) (by decide)
      norm_num at hw h10
      rcases h10 with h | h <;> linarith only [h, hw, htop, hpf, har, hsplit]
  · have hw := hspan hd' hk'
    have h9 := hcmp 9 hd' hk' (by decide) (by decide)
    norm_num at hw h9
    exfalso
    rcases h9 with h | h <;> linarith only [h, hw, htop, hpf, hal, har]
  · have hw := hspan hd' hk'
    have h9 := hcmp 9 hd' hk' (by decide) (by decide)
    norm_num at hw h9
    exfalso
    rcases h9 with h | h <;> linarith only [h, hw, htop, hpf, hal, har]
  · have hw := hspan hd' hk'
    have h10 := hcmp 10 hd' hk' (by decide) (by decide)
    norm_num at hw h10
    exfalso
    rcases h10 with h | h <;> linarith only [h, hw, htop, hpf, hal, har]
  · have hw := hspan hd' hk'
    have h8 := hcmp 8 hd' hk' (by decide) (by decide)
    norm_num at hw h8
    exfalso
    rcases h8 with h | h <;> linarith only [h, hw, htop, hpf, hal, har]

/-- Only the unit donor can remain after the compatible donor comparisons. -/
def ExteriorDonorUnitReceiverCases : Prop :=
  ∀ (U : Ultrafilter ℕ) (F : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U F P a → 33 / 364 ≤ a → a ≤ 13 / 140 →
    benchmark < P anchor → benchmark - a / 2 < P (anchor - 2 * a) →
    ∀ D : DonorGeometry U F a (anchor - 2 * a) (P (anchor - 2 * a)),
      D.step = 1 → D.parameter = 1 → 10 * a + 8 * D.span + 2 * P (anchor - 2 * a) ≤ 1 → False

/-- The physical unit receiver case suffices for the full lower strip. -/
theorem exteriorDonorCases_of_unitReceiverCases (h : ExteriorDonorUnitReceiverCases) :
    ExteriorDonorCases := by
  intro U F P a hP hclass hal har hex hpf D hprod hdv _
  obtain ⟨hd, hk, hlo, hhi, hU⟩ := lower_exterior_unit_donor D
    (hclass.mono fun _ hn => hn.1) hal har hpf hprod hdv
  exact h U F P a hP hlo hhi hex hpf D hd hk hU

/-- The upper part of the lower exterior already closes by the tenth word. -/
theorem lowerExteriorUpper : ScaledPrefixBound 420 anchor benchmark (13 / 140) (anchor / 3) := by
  apply scaledPrefixBound_of_profiles
  intro U F P a hP hclass _ hal har hex
  have hl : exteriorStart ≤ a := by norm_num [exteriorStart] at ⊢; linarith only [hal]
  obtain ⟨hpf, D, hprod, hdv, -⟩ := exterior_donor_of_excess doubledGate hP hclass hl har hex
  obtain ⟨hd, hk, _, _, hU⟩ := lower_exterior_unit_donor D
    (hclass.mono fun _ hn => hn.1) hl har hpf hprod hdv
  have hw := D.packing.1
  rw [hd, hk] at hw
  norm_num [benchmark] at hw hpf
  linarith only [hw, hU, hpf, hal]

end Erdos361.Row20
