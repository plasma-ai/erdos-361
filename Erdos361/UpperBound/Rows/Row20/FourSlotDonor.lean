module

public import Erdos361.UpperBound.Rows.Row20.FourSlots
public import Erdos361.UpperBound.Anchors.A15.DonorGeometry

import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The translated donor types in the first middle exterior strip -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20

open A15 Shared

/-- In the first middle exterior strip only the reflected odd step-two case remains
after the four-slot inequality and the compatible Lev comparisons. -/
theorem fourSlot_odd_donor_of_excess {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U F P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (F n))
    (hal : 3 / 28 ≤ a) (har : a ≤ 71 / 560) (hex : benchmark < P anchor) :
    ∃ D : DonorGeometry U F a (anchor - a) (P (anchor - a)),
      D.step = 2 ∧ D.parameter = 1 ∧ D.residue ≠ 0 ∧
        6 * a + 4 * D.span + 4 * P (anchor - a) ≤ 1 := by
  let p := P (anchor - a)
  have hpFloor : (3 * benchmark - a) / 2 < p := fourSlot_donor_mass hP hclass hal har hex
  have hpFloor' : (9 / 56 - a) / 2 < p := by
    norm_num [benchmark] at hpFloor
    linarith only [hpFloor]
  have hp : 0 < p := by linarith only [hpFloor', har]
  have ht : 0 ≤ anchor - a := by norm_num [anchor]; linarith only [har]
  have hT : Tendsto (fun n : ℕ => (⌊(anchor - a) * n⌋₊ : ℝ) / n) U (𝓝 (anchor - a)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le ht))
  obtain ⟨D, -⟩ := exists_donorGeometry hP hT hp (hclass.mono fun _ hn => hn.2)
  let w := D.span
  have htop : w ≤ 921 / 3080 - 2 * a := by
    have hw := D.packing.2.2
    change w ≤ anchor - a - a at hw
    norm_num [anchor] at hw
    linarith only [hw]
  let d := D.step
  let k := D.parameter
  have hd : 0 < d := D.positive.1
  have hk : 0 < k := D.positive.2
  have hdk : d * k ≤ 3 := by
    by_contra! h
    have h₀ : (4 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast h
    have h₁ : (d : ℝ) * k * p ≤ w := D.packing.1
    linarith only [mul_le_mul_of_nonneg_right h₀ hp.le, h₁, htop, hpFloor']
  have hd₃ := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk₃ := (Nat.le_mul_of_pos_left k hd).trans hdk
  have hd420 : d ∣ 420 := by interval_cases d <;> decide
  have htypes : (d = 1 ∧ k = 1) ∨ (d = 1 ∧ k = 2) ∨ (d = 1 ∧ k = 3) ∨
      (d = 3 ∧ k = 1) ∨ (d = 2 ∧ k = 1) := by
    interval_cases d <;> interval_cases k <;> omega
  have hcmp (d' k' h : ℕ) (hd' : d = d') (hk' : k = k') (hh : 2 * k' ≤ h)
      (hcompat : d ∣ h ∨ D.residue = 0) :
      (1 ≤ (h : ℝ) * a + 2 * k' * w - (k' : ℝ) * (k' + 1) * d' * p) ∨
      ((h : ℝ) * a + ((h : ℝ) - 2 * k') * w + (k' : ℝ) * (k' + 1) * d' * p ≤ 1) := by
    have hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = ((h + 0 + 0 : ℕ) : ZMod d) * D.residue := by
      filter_upwards [hclass] with n hn
      rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd420.trans hn.1)]
      rcases hcompat with hhdiv | hz
      · change 0 = (h : ZMod d) * D.residue
        rw [(ZMod.natCast_eq_zero_iff h d).mpr hhdiv, zero_mul]
      · rw [hz, mul_zero]
    have hh' : 2 * D.parameter ≤ h := by rwa [show D.parameter = k' from hk']
    have hns := D.cannot_straddle h 0 0 hh' hres
    change (1 ≤ _ * a + _ * w - (k : ℝ) * (k + 1) * d * p) ∨
      (_ * a + _ * w + (k : ℝ) * (k + 1) * d * p ≤ 1) at hns
    simpa only [hd', hk', show D.parameter = k' from hk', Nat.cast_zero, add_zero] using hns
  have hspan (d' k' : ℕ) (hd' : d = d') (hk' : k = k') : (d' : ℝ) * k' * p ≤ w := by
    have h : (d : ℝ) * k * p ≤ w := D.packing.1
    rwa [hd', hk'] at h
  rcases htypes with ⟨hd', hk'⟩ | ⟨hd', hk'⟩ | ⟨hd', hk'⟩ | ⟨hd', hk'⟩ | ⟨hd', hk'⟩
  · have h7 := hcmp 1 1 7 hd' hk' (by decide) (Or.inl (hd'.symm ▸ one_dvd 7))
    have h8 := hcmp 1 1 8 hd' hk' (by decide) (Or.inl (hd'.symm ▸ one_dvd 8))
    have hw := hspan 1 1 hd' hk'
    norm_num at h7 h8 hw
    have hL7 : 7 * a + 2 * w - 2 * p < 1 := by linarith only [htop, hpFloor', har]
    have hU7 := h7.resolve_left hL7.not_ge
    by_cases ha : 1 / 8 ≤ a
    · exfalso
      linarith only [hw, hU7, hpFloor', ha]
    · have hL8 : 8 * a + 2 * w - 2 * p < 1 := by linarith only [hU7, hpFloor', ha]
      have hU8 := h8.resolve_left hL8.not_ge
      exfalso
      linarith only [hU8, hw, hpFloor', hal]
  · have h7 := hcmp 1 2 7 hd' hk' (by decide) (Or.inl (hd'.symm ▸ one_dvd 7))
    have hw := hspan 1 2 hd' hk'
    norm_num at h7 hw
    exfalso
    rcases h7 with h | h <;> linarith only [h, hw, htop, hpFloor', hal, har]
  · have h7 := hcmp 1 3 7 hd' hk' (by decide) (Or.inl (hd'.symm ▸ one_dvd 7))
    have hw := hspan 1 3 hd' hk'
    norm_num at h7 hw
    exfalso
    rcases h7 with h | h <;> linarith only [h, hw, htop, hpFloor', hal, har]
  · have h6 := hcmp 3 1 6 hd' hk' (by decide) (Or.inl (hd'.symm ▸ (by decide : 3 ∣ 6)))
    have hw := hspan 3 1 hd' hk'
    norm_num at h6 hw
    exfalso
    rcases h6 with h | h <;> linarith only [h, hw, htop, hpFloor', hal, har]
  · by_cases hr : D.residue = 0
    · have h7 := hcmp 2 1 7 hd' hk' (by decide) (Or.inr hr)
      have hw := hspan 2 1 hd' hk'
      norm_num at h7 hw
      exfalso
      rcases h7 with h | h <;> linarith only [h, hw, htop, hpFloor', hal, har]
    · have h6 := hcmp 2 1 6 hd' hk' (by decide) (Or.inl (hd'.symm ▸ (by decide : 2 ∣ 6)))
      norm_num at h6
      have hL6 : 6 * a + 2 * w - 4 * p < 1 := by linarith only [htop, hpFloor', har]
      exact ⟨D, hd', hk', hr, h6.resolve_left hL6.not_ge⟩

end Erdos361.Row20
