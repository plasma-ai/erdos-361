module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.O2K3Growth
import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import Erdos361.UpperBound.Rows.Row6.O2UnitRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Physical rows of the four parameter-three O2 certificates -/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Shared

/-- All interval and donor inequalities used on the remaining parameter-three scale cells. -/
structure O2K3Rows (P : ℝ → ℝ) (a p w : ℝ) : Prop where
  mono : ∀ u v : ℝ, u ≤ v → P u - P v ≤ 0
  lip : ∀ u v : ℝ, u ≤ v → P v - P u ≤ v - u
  clipped : ∀ u v : ℝ, P v - P u ≤ max 0 (v - u)
  donor : ∀ t : ℝ, a + w ≤ t → t ≤ 37 / 84 - 3 * a → P t = p
  growthTwo : P (2 * a) - P (2 * a + 2 * w) ≤ -(3 * p)
  growthThree : P (3 * a) - P (3 * a + 3 * w) ≤ -(6 * p)
  reflect : ∀ (h : ℕ) (u v : ℝ), (h = 5 ∨ h = 6) → 0 ≤ u →
    1 - (6 * a + h * w) ≤ u → v ≤ 1 - 6 * a → P v - P u ≤ 3 * w - 6 * p
  empty : ∀ u v : ℝ, 1 - (7 * a + w + 12 * p) ≤ u →
    v ≤ 1 - (7 * a + 6 * w - 12 * p) → P v - P u ≤ 0
  triple : P (37 / 84) - P (37 / 84 - 3 * a) ≤ a

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Apply Lev growth directly and reflect it into a hole count at the omitted target. -/
theorem o2_k3_rows (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 5 / 48) (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 3)
    (hexcess : 3 / 28 < P (37 / 84)) : O2K3Rows P a (P (37 / 84 - 3 * a)) (D.b - a) := by
  have ha : 0 < a := by linarith
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ (by linarith) hexcess
  have hp : 0 < P (37 / 84 - 3 * a) := by linarith
  have hw : 0 ≤ D.b - a := sub_nonneg.mpr D.b_ge
  have hspan : 3 * P (37 / 84 - 3 * a) ≤ D.b - a := by simpa [hd, hk] using D.span
  have hx := leastPositive_actualPeriod hP ha
  refine ⟨fun u v h => sub_nonpos.mpr (profile_monotone hP.toIsProfile h),
    fun _ _ h => profile_sub_le hP.toIsProfile h, fun u v => profile_sub_le_max hP.toIsProfile u v,
    ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · intro t ht₁ ht₂
    have ht₁' : D.b ≤ t := by linarith
    apply le_antisymm (profile_monotone hP.toIsProfile ht₂)
    exact D.mass_eq.trans_le (profile_monotone hP.toIsProfile ht₁')
  · have h := o2_step_one_double_growth hP D hd hp (by linarith only [hspan, hp])
    rw [show 2 * D.b = 2 * a + 2 * (D.b - a) by ring] at h
    linarith only [h]
  · have h := o2_k3_growth hP D ha hd hk hp (h := 3) (m := 3) (by norm_num) (by norm_num) le_rfl
    norm_num at h
    linarith only [h]
  · intro h u v hh hu hlo hhi
    rcases le_or_gt u v with huv | huv
    swap
    · linarith only [profile_monotone hP.toIsProfile huv.le, hspan, hw]
    have hh₀ : 3 ≤ h := by omega
    have hg := o2_k3_growth hP D ha hd hk hp (m := 6) (by omega : 2 ≤ h) (by omega) (by omega)
    rw [ite_eq_right (by omega : h ≠ 2)] at hg
    push_cast [Nat.cast_sub hh₀] at hg
    have hreflect := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 0
      (bot := 6 * a) (top := 6 * a + h * (D.b - a)) (b := u) (t := v) (by positivity)
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg h) hw)) hu huv
    simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at hreflect
    rw [max_eq_left (by linarith only [hlo] : 1 - (6 * a + h * (D.b - a)) - u ≤ 0),
      max_eq_left (by linarith only [hhi] : v - 1 + 6 * a ≤ 0)] at hreflect
    linarith only [hg, hreflect]
  · intro u v hlo hhi
    rcases le_or_gt u v with huv | huv
    swap
    · exact sub_nonpos.mpr (profile_monotone hP.toIsProfile huv.le)
    have hk' : D.toPrefixDonor.k = 3 := hk
    have hd' : D.toPrefixDonor.d = 1 := hd
    refine o2_unit_empty hP D.toPrefixDonor hd' (h := 7) (j := 1) (by rw [hk']; norm_num)
      (by norm_num) huv ?_ ?_
    · norm_num [A10.PrefixDonor.right, hd', hk']
      linarith only [hlo]
    · norm_num [A10.PrefixDonor.left, hd', hk']
      linarith only [hhi]

end Erdos361.Row6
