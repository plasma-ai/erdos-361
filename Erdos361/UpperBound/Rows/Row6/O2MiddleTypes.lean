module

public import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
public import Erdos361.UpperBound.Anchors.A10.Donor
public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Small Lev types on the middle O2 band

A ninefold donor block excludes `(d, k) = (3, 1)` by its right endpoint. The eightfold blocks
of `(4, 1)` and `(2, 2)` give lower bounds on the least scale. Together with the eight KR5 rows,
those lower bounds exclude both types. For step one and parameter three or four, the ninth block
strengthens the span bound.
The compatible eighth and tenth blocks bound the scale below for `(2,1)`. -/

@[expose] public section

namespace Erdos361.Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A donor of type `(3, 1)` cannot give strict excess on the middle O2 band. -/
theorem profile_le_o2_of_three_one (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 5 / 48)
    (D : A10.PrefixDonor U S P a (37 / 84 - 3 * a)) (hd : D.d = 3) (hk : D.k = 1) :
    P (37 / 84) ≤ 3 / 28 := by
  by_contra! hexcess
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ (by linarith) hexcess
  have hdclass : ∀ᶠ n : ℕ in U, D.d ∣ n := hclass.mono fun _ hn => by
    rw [hd]
    exact (by norm_num : 3 ∣ 4620).trans hn
  have hblock := D.no_straddle_of_dvd hP (h := 9) (by rw [hk]; norm_num) (by rw [hd]; norm_num) hdclass
  have hspan := D.span
  rw [hd, hk] at hspan
  norm_num at hspan
  have hleft : D.left 9 < 1 := by
    norm_num [A10.PrefixDonor.left, hd, hk]
    linarith [D.b_le]
  have hright : D.right 9 ≤ 1 := le_of_not_gt fun h => hblock ⟨hleft, h⟩
  norm_num [A10.PrefixDonor.right, hd, hk] at hright
  linarith

/-- The two product-four types on the middle O2 band are excluded by an eightfold block and the
profile bound from the eight KR5 rows. -/
theorem profile_le_o2_of_product_four (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 5 / 48)
    (D : A10.PrefixDonor U S P a (37 / 84 - 3 * a))
    (htype : (D.d = 4 ∧ D.k = 1) ∨ (D.d = 2 ∧ D.k = 2))
    (hbound : P (37 / 84) ≤ 37 / 168 - 13 * a / 12 - (D.b - a) / 6 +
      max 0 (3 * (37 / 84) - 3 * a - (D.b - a) - 1) / 6) : P (37 / 84) ≤ 3 / 28 := by
  by_contra! hexcess
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ (by linarith) hexcess
  rcases htype with ⟨hd, hk⟩ | ⟨hd, hk⟩
  all_goals
    have hdclass : ∀ᶠ n : ℕ in U, D.d ∣ n := hclass.mono fun _ hn => by
      exact (show D.d ∣ 4620 by rw [hd]; norm_num).trans hn
    have hblock := D.no_straddle_of_dvd hP (h := 8) (by rw [hk]; norm_num) (by rw [hd]; norm_num) hdclass
    have hspan := D.span
    rw [hd, hk] at hspan
    norm_num at hspan
    have hleft : D.left 8 < 1 := by
      norm_num [A10.PrefixDonor.left, hd, hk]
      linarith [D.b_le]
    have hright : D.right 8 ≤ 1 := le_of_not_gt fun h => hblock ⟨hleft, h⟩
    norm_num [A10.PrefixDonor.right, hd, hk] at hright
    rcases le_or_gt (3 * (37 / 84) - 3 * a - (D.b - a) - 1) 0 with h | h
    · rw [max_eq_left h] at hbound
      linarith
    · rw [max_eq_right h.le] at hbound
      linarith

/-- The ninth block and the KR5 bound exclude type `(1,3)` from `25/252` onward. -/
theorem profile_le_o2_of_one_three_high (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 25 / 252 ≤ a) (ha₂ : a ≤ 5 / 48)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 3)
    (hbound : P (37 / 84) ≤ 37 / 168 - 13 * a / 12 - (D.b - a) / 6 +
      max 0 (3 * (37 / 84) - 3 * a - (D.b - a) - 1) / 6) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass (by linarith) (by linarith) hexcess
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hk' : D.toPrefixDonor.k = 3 := hk
  have h₉ := D.toPrefixDonor.no_straddle_of_dvd hP (h := 9) (by rw [hk']; norm_num)
    (by rw [hd']; norm_num) (Filter.Eventually.of_forall fun n => by rw [hd']; exact one_dvd n)
  have hspan := D.span
  rw [hd, hk] at hspan
  norm_num at hspan
  have hright : 1 < D.toPrefixDonor.right 9 := by
    norm_num [A10.PrefixDonor.right, hd', hk']
    linarith
  have hleft := le_of_not_gt fun h => h₉ ⟨h, hright⟩
  norm_num [A10.PrefixDonor.left, hd', hk'] at hleft
  have htrim : 3 * (37 / 84) - 3 * a - (D.b - a) - 1 ≤ 0 := by linarith
  rw [max_eq_left htrim] at hbound
  linarith

/-- Strict excess for type `(1,4)` leaves the target between blocks eight and nine. -/
theorem o2_one_four_blocks_of_excess (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 5 / 48)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 4)
    (hbound : P (37 / 84) ≤ 37 / 168 - 13 * a / 12 - (D.b - a) / 6 +
      max 0 (3 * (37 / 84) - 3 * a - (D.b - a) - 1) / 6)
    (hexcess : 3 / 28 < P (37 / 84)) : D.toPrefixDonor.right 8 ≤ 1 ∧ 1 ≤ D.toPrefixDonor.left 9 := by
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ (by linarith) hexcess
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hk' : D.toPrefixDonor.k = 4 := hk
  have hno {h : ℕ} (hh : 8 ≤ h) := D.toPrefixDonor.no_straddle_of_dvd hP (h := h)
    (by simpa [hk'] using hh)
    (by rw [hd']; norm_num) (Filter.Eventually.of_forall fun n => by rw [hd']; exact one_dvd n)
  have hspan := D.span
  rw [hd, hk] at hspan
  norm_num at hspan
  have hright : 1 < D.toPrefixDonor.right 9 := by
    norm_num [A10.PrefixDonor.right, hd', hk']
    linarith
  refine ⟨le_of_not_gt fun hright₈ => ?_, le_of_not_gt fun h => hno (h := 9) (by norm_num) ⟨h, hright⟩⟩
  have hleft₈ := le_of_not_gt fun h => hno (h := 8) (by norm_num) ⟨h, hright₈⟩
  norm_num [A10.PrefixDonor.left, hd', hk'] at hleft₈
  have htrim : 3 * (37 / 84) - 3 * a - (D.b - a) - 1 ≤ 0 := by linarith
  rw [max_eq_left htrim] at hbound
  linarith

/-- The ninth block and the KR5 bound exclude type `(1,4)` from `16/161` onward. -/
theorem profile_le_o2_of_one_four_high (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 16 / 161 ≤ a) (ha₂ : a ≤ 5 / 48)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 4)
    (hbound : P (37 / 84) ≤ 37 / 168 - 13 * a / 12 - (D.b - a) / 6 +
      max 0 (3 * (37 / 84) - 3 * a - (D.b - a) - 1) / 6) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass (by linarith) (by linarith) hexcess
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hk' : D.toPrefixDonor.k = 4 := hk
  have hleft := (o2_one_four_blocks_of_excess hP hclass (by linarith) ha₂ D hd hk hbound hexcess).2
  norm_num [A10.PrefixDonor.left, hd', hk'] at hleft
  rcases le_or_gt (3 * (37 / 84) - 3 * a - (D.b - a) - 1) 0 with h | h
  · rw [max_eq_left h] at hbound
    linarith
  · rw [max_eq_right h.le] at hbound
    linarith

/-- The eighth and tenth blocks of type `(2,1)` bracket the target and force `13/133 < a`. -/
theorem o2_two_one_blocks_of_excess (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 5 / 48)
    (D : O2Donor U S P a) (hd : D.d = 2) (hk : D.k = 1)
    (hexcess : 3 / 28 < P (37 / 84)) :
    13 / 133 < a ∧ D.toPrefixDonor.right 8 ≤ 1 ∧ 1 ≤ D.toPrefixDonor.left 10 := by
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ (by linarith) hexcess
  have hd' : D.toPrefixDonor.d = 2 := hd
  have hk' : D.toPrefixDonor.k = 1 := hk
  have hclass' : ∀ᶠ n : ℕ in U, D.toPrefixDonor.d ∣ n := hclass.mono fun _ hn => by
    rw [hd']
    exact (by norm_num : 2 ∣ 4620).trans hn
  have h₈ := D.toPrefixDonor.no_straddle_of_dvd hP (h := 8) (by rw [hk']; norm_num)
    (by rw [hd']; norm_num) hclass'
  have h₁₀ := D.toPrefixDonor.no_straddle_of_dvd hP (h := 10) (by rw [hk']; norm_num)
    (by rw [hd']; norm_num) hclass'
  have hspan₁ := D.span
  have hspan₂ := D.span_hi
  rw [hd, hk] at hspan₁ hspan₂
  norm_num at hspan₁ hspan₂
  have hleft₈ : D.toPrefixDonor.left 8 < 1 := by
    norm_num [A10.PrefixDonor.left, hd', hk']
    linarith [D.b_le]
  have hright₁₀ : 1 < D.toPrefixDonor.right 10 := by
    norm_num [A10.PrefixDonor.right, hd', hk']
    linarith
  have hright₈ := le_of_not_gt fun h => h₈ ⟨hleft₈, h⟩
  have hleft₁₀ := le_of_not_gt fun h => h₁₀ ⟨h, hright₁₀⟩
  refine ⟨?_, hright₈, hleft₁₀⟩
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at hright₈ hleft₁₀
  linarith

end Erdos361.Row6
