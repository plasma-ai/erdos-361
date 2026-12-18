module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.Mid
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row6.O2K3Growth
import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import Erdos361.UpperBound.Rows.Row6.PairCap
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The middle parameter-four KR4 bound

The KR4 recipe for threshold eight extends down to `8/81` with the width cap
from KR5. Both triple surcharges have the same affine cost, leaving just
one positive part in the final inequality.
-/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Thirteen interval inequalities exclude parameter four on the upper part of the middle band. -/
theorem profile_le_o2_of_one_four_kr4 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha₁ : 8 / 81 ≤ a) (ha₂ : a ≤ 16 / 161)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 4) (h₉ : 1 ≤ D.toPrefixDonor.left 9)
    (hKR : P (37 / 84) ≤ 37 / 168 - 13 * a / 12 - (D.b - a) / 6 +
      max 0 (3 * (37 / 84) - 3 * a - (D.b - a) - 1) / 6) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  let s : ℝ := 37 / 84
  let b := D.b
  let p := P (s - 3 * a)
  have hs : s = 37 / 84 := rfl
  have ha : 0 < a := by linarith only [ha₁]
  have hbp : b ≤ s - 3 * a := D.b_le
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass (by linarith only [ha₁])
    (by linarith only [ha₂]) hexcess
  have hp : 3 / 28 - a < p := by dsimp [p, s]; linarith only [hfloor, hexcess]
  have hp₀ : 0 < p := by linarith only [hp, ha₂]
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hk' : D.toPrefixDonor.k = 4 := hk
  have hspan := D.span
  norm_num [hd, hk] at hspan
  change 4 * p ≤ b - a at hspan
  have hb : a < b := by linarith only [hp₀, hspan]
  norm_num [A10.PrefixDonor.left, hd', hk'] at h₉
  change 1 ≤ 9 * a + 8 * (b - a) - 20 * p at h₉
  rw [max_eq_left (by linarith only [hspan, hp, ha₂])] at hKR
  have hwidth : b - a ≤ 19 / 28 - 13 * a / 2 := by linarith only [hKR, hexcess]
  have h420 := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hy := D.actualPeriod ha
  have hx := leastPositive_actualPeriod hP ha
  have hstep := D.smallStep hP (by rw [hd]; norm_num)
  have hcap := leastWindowPairCap hP hclass hexcess (by linarith only [ha₁])
  have r0 : P a ≤ 0 :=
    (profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl).le
  have r1 : -P b ≤ -p := neg_le_neg D.mass_eq.le
  have r2 : P (s - 3 * a) ≤ p := le_rfl
  have r3 := profile_sub_le hP.toIsProfile (show 3 * a + b ≤ s by linarith only [hbp])
  have hu : 0 ≤ s - 2 * a - b := by linarith only [hbp, ha]
  have huv : s - 2 * a - b ≤ b := by
    rw [hs]
    linarith only [hspan, hp, ha₂]
  have r4 := growthLimit hP.toIsProfile hx (h := 1) le_rfl 1 hu huv
  have r5 := growthLimit hP.toIsProfile hx (h := 1) le_rfl 1
    (bot := s - a - b) (top := 2 * b) (by linarith only [hu, ha]) (by linarith only [huv, hb])
  have r6 := growthLimit hP.toIsProfile hy (h := 1) le_rfl 1 ha.le (by linarith only [hbp] :
    a ≤ s - 2 * a - b)
  have r7 := growthLimit hP.toIsProfile hx (h := 1) le_rfl 2 hu huv
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at r4 r5 r6 r7
  rw [show s - 2 * a - b + a = s - a - b by ring, show b + a = a + b by ring] at r4
  rw [show s - a - b + a = s - b by ring, show 2 * b + a = a + 2 * b by ring] at r5
  rw [show s - 2 * a - b + b = s - 2 * a by ring] at r6
  change P (s - 2 * a - b) - P a ≤ P (s - 2 * a) - P (a + b) at r6
  rw [show s - 2 * a - b + 2 * a = s - b by ring, show b + 2 * a = 2 * a + b by ring] at r7
  have r8 := neg_le_neg (o2_step_one_double_growth hP D hd hp₀ (by linarith only [hspan, hp₀]))
  change -(P (2 * b) - P (2 * a)) ≤ -(3 * p) at r8
  have hcut : 0 ≤ s - 2 * a := by
    rw [hs]
    linarith only [ha₂]
  have r9 := hcap (3 * a) (s - 2 * a) (by linarith only [ha]) hcut
    (by rw [hs]; linarith only [ha₂])
  have r10 := pairTrim hP hclass hexcess (by linarith only [ha₁]) (s - b) (s - 2 * a)
    (by linarith only [hbp, ha]) hcut
  simp only [windowMass] at r9 r10
  rw [show 3 * a - a = 2 * a by ring, show s - 2 * a - a = s - 3 * a by ring] at r9
  rw [show s - b - a = s - a - b by ring, show s - 2 * a - a = s - 3 * a by ring,
    show s - b + (s - 2 * a) - (1 + a) / 2 = 2 * s - b - 5 * a / 2 - 1 / 2 by ring] at r10
  have hb₁ : b < 1 := by
    have hbp' : b ≤ 37 / 84 - 3 * a := hbp
    linarith only [hbp', ha]
  let htriple {u v w : ℝ} :=
    o2_trimmed_triple_above_donor hP h420 ha hb hb₁ hstep hy le_rfl (u := u) (v := v) (w := w)
  have r11 := htriple (u := 2 * b) (v := 3 * a + b) (w := s)
    (by linarith only [ha, hb]) (by linarith only [ha, hb]) (by rw [hs]; norm_num)
  have r12 := htriple (u := 2 * a + b) (v := a + 2 * b) (w := s)
    (by linarith only [ha, hb]) (by linarith only [ha, hb]) (by rw [hs]; norm_num)
  simp only [windowMass] at r11 r12
  rw [show 2 * b + (3 * a + b) + s - 1 - b = 3 * a + 2 * b + s - 1 by ring,
    show 2 * b - b = b by ring, show 3 * a + b - b = 3 * a by ring] at r11
  rw [show 2 * a + b + (a + 2 * b) + s - 1 - b = 3 * a + 2 * b + s - 1 by ring,
    show 2 * a + b - b = 2 * a by ring, show a + 2 * b - b = a + b by ring] at r12
  have hpos : 0 ≤ 3 * a + 2 * b + s - 1 := by
    rw [hs]
    linarith only [h₉, hp, ha₂]
  rw [max_eq_right hpos] at r11 r12
  have hbound : P s ≤ 23 * a / 10 + s - 7 * p / 5 + 7 * (b - a) / 5 - 3 / 5 +
      max 0 (2 * s - b - 5 * a / 2 - 1 / 2) / 5 := by
    linear_combination (3 / 5 : ℝ) * r0 + (1 / 5 : ℝ) * r1 + (3 / 5 : ℝ) * r2 +
      (2 / 5 : ℝ) * r3 + (2 / 5 : ℝ) * r4 + (1 / 5 : ℝ) * r5 + (3 / 5 : ℝ) * r6 +
      (1 / 5 : ℝ) * r7 + (3 / 5 : ℝ) * r8 + (2 / 5 : ℝ) * r9 + (1 / 5 : ℝ) * r10 +
      (2 / 5 : ℝ) * r11 + (1 / 5 : ℝ) * r12
  change 3 / 28 < P s at hexcess
  rw [hs] at hbound hexcess
  simp only [max_def] at hbound
  split_ifs at hbound <;> linarith only [hbound, hwidth, hp, ha₁, hexcess]

end Erdos361.Row6
