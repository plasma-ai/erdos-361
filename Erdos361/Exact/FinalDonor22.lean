module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.Certificates.Cert8A.Rows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row24.SixfoldHeavy
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The step-two donor of parameter two at 37/84

The eighth block and the donor bound force a single equality case.
The sixth block then excludes half the sites in the reflected shell.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The reflected sixth block makes the heavy donor bound strict. -/
theorem final_donor_22 (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 2 / 21 < a) (ha₂ : a < 5 / 48) (D : O2Donor U S P a)
    (hd : D.d = 2) (hk : D.k = 2) (hp : 3 / 28 - a ≤ P (37 / 84 - 3 * a))
    (hcap : WindowPairCap P a) (hm : 3 / 28 ≤ P (37 / 84)) : False := by
  have ha : 0 < a := by linarith only [ha₁]
  have hspan := D.span
  norm_num [hd, hk] at hspan
  have hab : a < D.b := by linarith only [hspan, hp, ha₂]
  have hb : D.b < 1 := by linarith only [D.b_le, ha]
  have hy := D.actualPeriod ha
  have hstep := D.smallStep hP (by rw [hd]; norm_num)
  have hbound := o2_heavy_donor_bound hP hclass ha₁.le (by linarith only [ha₂]) hab D.b_le
    hy D.mass_eq.symm hstep hcap
  rw [max_eq_left (by linarith only [hspan, hp, ha₂])] at hbound
  -- The eighth block ends at or below the target.
  have hdclass : ∀ᶠ n : ℕ in U, D.d ∣ n := hclass.mono fun _ hn =>
    (show D.d ∣ 4620 by rw [hd]; norm_num).trans hn
  have hblock := D.toPrefixDonor.no_straddle_of_dvd hP (h := 8) (by rw [hk]; norm_num)
    (by rw [hd]; norm_num) hdclass
  have hleft : D.toPrefixDonor.left 8 < 1 := by
    norm_num [A10.PrefixDonor.left, hd, hk]
    linarith only [D.b_le, hp, ha₂]
  have hright : D.toPrefixDonor.right 8 ≤ 1 := le_of_not_gt fun h => hblock ⟨hleft, h⟩
  norm_num [A10.PrefixDonor.right, hd, hk] at hright
  have ha' : a = 1 / 10 := by linarith only [hspan, hp, hright, hbound, hm]
  have hb' : D.b = 9 / 70 := by linarith only [hspan, hp, ha', hbound, hm]
  have hp' : P (37 / 84 - 3 * a) = 1 / 140 := by linarith only [hspan, hp, ha', hb']
  -- Complement the sixth block in the target to exclude the even sites.
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod D.d) - 0 = (6 : ℕ) * D.r := by
    filter_upwards [hdclass] with n hn
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hn,
      (ZMod.natCast_eq_zero_iff 6 D.d).mpr (by rw [hd]; norm_num), zero_mul, sub_zero]
  have hsite := Row24.profile_mul_sub_le_of_reflected_class hP D.d_pos
    (D.lower_limit 6) (D.upper_limit 6) hres (D.contains 6 (by rw [hk]; norm_num))
    (u := 3 * a) (w := 37 / 84 - D.b) (by linarith only [ha])
    (by linarith only [ha', hb'])
    (by rw [hp']; norm_num [hd, hk, ha', hb'])
    (by rw [hp']; norm_num [hd, hk, ha', hb'])
  norm_num [hd] at hsite
  -- Keep the two translations, the window pair and both triples separately.
  have h420 := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hx := leastPositive_actualPeriod hP ha
  have hx₂ := Certificates.Cert8A.actualPeriod_mul hP ha (show 1 ≤ (2 : ℕ) by norm_num)
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have htranslation := growthLimit hP.toIsProfile hy (h := 1) le_rfl 1
    (bot := a) (top := 37 / 84 - 2 * a - D.b) ha.le (by linarith only [D.b_le])
  have hgrowth := growthLimit hP.toIsProfile hx (h := 1) le_rfl 1 ha.le hab.le
  norm_num at htranslation hgrowth
  have hpair := hcap (3 * a) (37 / 84 - 2 * a) (by linarith only [ha])
    (by linarith only [ha']) (by linarith only [ha'])
  have htriple₁ := o2_trimmed_triple_above_donor hP h420 ha hab hb hstep hy le_rfl
    (u := a + D.b) (v := 37 / 84) (w := 37 / 84)
    (by linarith only [ha, hab]) (by norm_num) (by norm_num)
  have htriple₂ := o2_trimmed_triple_above_donor hP h420 ha hab hb hstep hx₂
    (by push_cast; linarith only [ha', hb']) (u := 37 / 84 - D.b) (v := 37 / 84) (w := 37 / 84)
    (by linarith only [hb']) (by norm_num) (by norm_num)
  norm_num at htriple₂
  rw [max_eq_left (by linarith only [ha'])] at htriple₁
  rw [max_eq_left (by linarith only [ha', hb'])] at htriple₂
  simp only [windowMass] at hpair htriple₁ htriple₂
  rw [show 3 * a - a = 2 * a by ring,
    show (37 / 84 : ℝ) - 2 * a - a = 37 / 84 - 3 * a by ring] at hpair
  rw [show a + D.b - D.b = a by ring] at htriple₁
  rw [show (37 / 84 : ℝ) - D.b - 2 * a = 37 / 84 - 2 * a - D.b by ring] at htriple₂
  rw [show a + a = 2 * a by ring, add_comm D.b a, ← D.mass_eq] at hgrowth
  linarith only [hsite, htranslation, hgrowth, hpair, htriple₁, htriple₂, hzero, hm,
    ha', hb', hp']

end Erdos361.Reciprocal
