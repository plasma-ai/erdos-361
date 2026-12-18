module

public import Erdos361.UpperBound.Anchors.A15.DonorGeometry
import all Erdos361.UpperBound.Rows.Row20.LowerExteriorReceiver
import Erdos361.UpperBound.Rows.T3.Gaps
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unit donors at equality on the two-sevenths plateau

Reflect only compact subintervals of the two gaps. This permits
equality at the endpoints of the filled Lev intervals.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row20

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t p : ℝ}

/-- The reflected interval has zero mass even when either edge
coincides with the edge of the filled interval. -/
private theorem two_band_unit_gap (hP : StandingProfile U S P a)
    (D : A15.DonorGeometry U S a t p) (hd : D.step = 1) (hk : D.parameter = 1)
    (ha₀ : 33 / 364 ≤ a) (ha₁ : a ≤ 13 / 140) (hpf : 3 / 56 - a / 2 ≤ p)
    (h10 : 10 * a + 8 * D.span + 2 * p ≤ 1) (h j : ℕ) (l u : ℝ)
    (hh : 2 ≤ h) (hj : 0 < j) (hl : 0 ≤ l) (hlu : l ≤ u)
    (hlo : (h : ℝ) * (13 / 140) ≤ 1 - j * u)
    (hhi : 1 - j * l ≤ (h : ℝ) * (3 / 56 + (33 / 364) / 2)) : P u = P l := by
  have hw := D.packing.1
  norm_num [hd, hk] at hw
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hL : (h : ℝ) * a + 2 * D.span - 2 * p ≤ 1 - j * u := by
    have hmono := mul_le_mul_of_nonneg_left ha₁ (show (0 : ℝ) ≤ h - 5 / 4 by linarith)
    linarith only [h10, hpf, hmono, hlo]
  have hR : 1 - j * l ≤ (h : ℝ) * a + ((h : ℝ) - 2) * D.span + 2 * p := by
    have hm := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hh')
    have ha : (3 / 56 + (33 / 364) / 2 : ℝ) ≤ a + p := by linarith only [hpf, ha₀]
    have hm' := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg h)
    linarith only [hm, hm', hhi]
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod D.step) - (j : ZMod D.step) * 0 =
      (h : ZMod D.step) * D.residue := Eventually.of_forall fun n => by
    rw [step_one_zero D hd n, step_one_zero D hd D.residue, mul_zero, mul_zero, sub_zero]
  apply T3.profile_eq_of_gap hP hl hlu
  intro x y hx hy
  have hjx := mul_lt_mul_of_pos_left hx hj'
  have hjy := mul_lt_mul_of_pos_left hy hj'
  have havoid := D.avoids_repeated_reflection (h := h) (j := j) (l := x) (u := y)
    hP (by rw [hk]; exact hh) (by linarith only [hlo, hjy, hh']) hres
    (by norm_num [hk, hd]; linarith only [hL, hjy])
    (by norm_num [hk, hd]; linarith only [hR, hjx])
  filter_upwards [havoid] with n hn
  exact fun z hz hzx hzy => hn z hz (step_one_zero D hd z) hzx hzy

/-- Every loss in the three bands costs more mass than the
five reflected strips can recover. -/
theorem two_band_large_gaps (hP : StandingProfile U S P a)
    (D : A15.DonorGeometry U S a t p) (hd : D.step = 1) (hk : D.parameter = 1)
    (ha₀ : 33 / 364 ≤ a) (ha₁ : a ≤ 13 / 140) (hpf : 3 / 56 - a / 2 ≤ p)
    (h10 : 10 * a + 8 * D.span + 2 * p ≤ 1) (hm : P (921 / 3080) = 3 / 56) :
    P (1 / 10) - P (1 / 11) = 1 / 110 ∧
      P (921 / 3080) - P (3 / 11) = 921 / 3080 - 3 / 11 := by
  have gap := two_band_unit_gap hP D hd hk ha₀ ha₁ hpf h10
  have hg₁ : P (101 / 560) = P (73 / 728) := by
    calc
      _ = P (5 / 28) := by apply gap 3 4 <;> norm_num
      _ = P (7 / 40) := by apply gap 5 3 <;> norm_num
      _ = P (23 / 140) := by apply gap 7 2 <;> norm_num
      _ = P (31 / 280) := by apply gap 9 1 <;> norm_num
      _ = P (57 / 560) := by apply gap 6 4 <;> norm_num
      _ = _ := by apply gap 2 8 <;> norm_num
  have hg₂ : P (19 / 70) = P (73 / 364) := by
    calc
      _ = P (15 / 56) := by apply gap 2 3 <;> norm_num
      _ = P (9 / 35) := by apply gap 5 2 <;> norm_num
      _ = P (31 / 140) := by apply gap 8 1 <;> norm_num
      _ = P (57 / 280) := by apply gap 6 2 <;> norm_num
      _ = _ := by apply gap 2 4 <;> norm_num
  have hc₁ := reflectedStrip hP (j := 10) (l := 33 / 364) (u := 1 / 11) (L := 1 / 11) (R := 1 / 10)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc₂ := reflectedStrip hP (j := 9) (l := 1 / 10) (u := 73 / 728) (L := 1 / 11) (R := 1 / 10)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc₃ := reflectedStrip hP (j := 5) (l := 101 / 560) (u := 2 / 11) (L := 1 / 11) (R := 1 / 10)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc₄ := reflectedStrip hP (j := 4) (l := 1 / 5) (u := 73 / 364) (L := 2 / 11) (R := 1 / 5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc₅ := reflectedStrip hP (j := 3) (l := 19 / 70) (u := 3 / 11) (L := 2 / 11) (R := 1 / 5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv₁ := profile_sub_le hP.toIsProfile (show (1 / 11 : ℝ) ≤ 1 / 10 by norm_num)
  have hv₂ := profile_sub_le hP.toIsProfile (show (2 / 11 : ℝ) ≤ 1 / 5 by norm_num)
  have hlast := profile_sub_le hP.toIsProfile (show (3 / 11 : ℝ) ≤ 921 / 3080 by norm_num)
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (33 / 364) ha₀
  push_cast at hc₁ hc₂ hc₃ hc₄ hc₅
  constructor <;> linarith only [hc₁, hc₂, hc₃, hc₄, hc₅, hv₁, hv₂, hlast, hzero, hg₁, hg₂, hm]

end Erdos361.Reciprocal
