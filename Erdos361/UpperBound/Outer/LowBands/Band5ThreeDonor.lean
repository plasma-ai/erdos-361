module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.ShortDonor
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Direct hits from band-five donors

In the source cell from `5/84` to `31/504`, an excess needs donor mass at least
`317/86688` by the terminal word of five copies of row zero and one copy of row two.
A donor of this mass would make the target, using sixteen copies unless its difference
step is three, when fifteen copies give the target. In the two-row interval from
`11/126` to `5/56`, ten or eleven copies give the target at the required floor.
-/

@[expose] public section

open Filter Topology

namespace Erdos361

private theorem donor_hit_of_levBlock {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    {d h : ℕ} {ρ : ZMod d} (hdh : d ∣ h) (hd420 : d ∣ 420)
    {A Z : ℕ → ℝ} {α ζ : ℝ}
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hmem : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n)
    (hleft : α < 1) (hright : 1 < ζ) : False := by
  have habs : ∀ᶠ n : ℕ in U, False := by
    filter_upwards [hP.omits, hn, hmem, hP.le_atTop (eventually_gt_atTop 0),
      hA.eventually (gt_mem_nhds hleft), hZ.eventually (lt_mem_nhds hright)]
      with n hmiss hdiv hb hn₀ hlo hhi
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hres : (n : ZMod d) = (h : ZMod d) * ρ := by
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hd420.trans hdiv),
        (ZMod.natCast_eq_zero_iff _ _).mpr hdh, zero_mul]
    have hlo' := (div_lt_iff₀ hnR).mp hlo
    have hhi' := (lt_div_iff₀ hnR).mp hhi
    exact hmiss (hb n hres (by linarith only [hlo']) (by linarith only [hhi']))
  exact eventually_const.mp habs

/-- On the first three-row donor interval, a donor of the required mass represents the target. -/
theorem band5_threeDonor_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : 5 / 84 ≤ a) (ha' : a ≤ 31 / 504) :
    P (4 / 21 - 2 * a) < 317 / 86688 := by
  by_contra! hp
  set p := P (4 / 21 - 2 * a)
  have hp₀ : 0 < p := by linarith only [hp]
  have ht : (0 : ℝ) ≤ 4 / 21 - 2 * a := by linarith only [ha']
  obtain ⟨w, d, j, ρ, -, hwt, hd, hj, hdj, -, -, hblock⟩ := shortDonor_levBlock hP ht hp₀
  have hw : w ≤ 4 / 21 - 3 * a := by linarith only [hwt]
  have hdj₄ : (d : ℝ) * j < 4 := by
    by_contra! hdj₄
    have h := (mul_le_mul_of_nonneg_right hdj₄ hp₀.le).trans hdj
    linarith only [h, hw, ha, hp]
  have hdj₃ : d * j ≤ 3 := by
    have hdj' : d * j < 4 := by exact_mod_cast hdj₄
    omega
  have hd₃ : d ≤ 3 := (Nat.le_mul_of_pos_right _ (by omega)).trans hdj₃
  have hj₃ : j ≤ 3 := (Nat.le_mul_of_pos_left _ (by omega)).trans hdj₃
  have hhit (h : ℕ) (hh : 2 * j ≤ h) (hdh : d ∣ h) (hd420 : d ∣ 420)
      (hleft : (h : ℝ) * a + 2 * j * w - j * (j + 1) * d * p < 1)
      (hright : (1 : ℝ) < h * a + (h - 2 * j) * w + j * (j + 1) * d * p) : False := by
    obtain ⟨A, Z, hA, hZ, hmem⟩ := hblock h hh
    exact donor_hit_of_levBlock hP hn hdh hd420 hA hZ hmem hleft hright
  interval_cases d <;> interval_cases j <;> norm_num at hdj₃
  all_goals first
    | apply hhit 16 (by decide) (by decide) (by decide)
      all_goals norm_num at hdj ⊢; linarith only [ha, ha', hp, hw, hdj]
    | apply hhit 15 (by decide) (by decide) (by decide)
      all_goals norm_num at hdj ⊢; linarith only [ha, ha', hp, hw, hdj]

/-- On the second three-row donor cell, the stronger floor hits the target in sixteen copies. -/
theorem band5_threeDonor_second_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : 31 / 504 ≤ a) (ha' : a ≤ 1 / 16) :
    P (4 / 21 - 2 * a) < 1 / 300 := by
  by_contra! hp
  set p := P (4 / 21 - 2 * a)
  have hp₀ : 0 < p := by linarith only [hp]
  have ht : (0 : ℝ) ≤ 4 / 21 - 2 * a := by linarith only [ha']
  obtain ⟨w, d, j, ρ, -, hw, hd, hj, hdj, -, -, hblock⟩ := shortDonor_levBlock hP ht hp₀
  have hdj₂ : (d : ℝ) * j < 2 := by
    by_contra! hdj₂
    have h := (mul_le_mul_of_nonneg_right hdj₂ hp₀.le).trans hdj
    linarith only [h, hw, ha, hp]
  have hdj₁ : d * j = 1 := by
    have hdj' : d * j < 2 := by exact_mod_cast hdj₂
    have hpos := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < j)
    omega
  obtain rfl := Nat.eq_one_of_mul_eq_one_right hdj₁
  obtain rfl := Nat.eq_one_of_mul_eq_one_left hdj₁
  obtain ⟨A, Z, hA, hZ, hmem⟩ := hblock 16 (by decide)
  norm_num at hdj
  exact donor_hit_of_levBlock hP hn (by decide) (by decide) hA hZ hmem
    (by norm_num; linarith only [ha', hp, hw])
    (by norm_num; linarith only [ha, hp, hdj])

private theorem band5_twoDonor_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a v : ℝ} (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : (29 / 336 ≤ a ∧ a ≤ 11 / 126 ∧ v = 1 / 126) ∨
      (11 / 126 ≤ a ∧ a ≤ 5 / 56 ∧ v = 5 / 672)) :
    P (4 / 21 - a) < v := by
  by_contra! hp
  set p := P (4 / 21 - a)
  have hp₀ : 0 < p := by
    rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith only [hp]
  have ht : (0 : ℝ) ≤ 4 / 21 - a := by
    rcases ha with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> linarith only [h]
  obtain ⟨w, d, j, ρ, -, hw, hd, hj, hdj, -, -, hblock⟩ := shortDonor_levBlock hP ht hp₀
  have hdj₃ : (d : ℝ) * j < 3 := by
    by_contra! hdj₃
    have h := (mul_le_mul_of_nonneg_right hdj₃ hp₀.le).trans hdj
    rcases ha with ⟨hlo, _, rfl⟩ | ⟨hlo, _, rfl⟩ <;> linarith only [h, hw, hlo, hp]
  have hdj₂ : d * j ≤ 2 := by
    have hdj' : d * j < 3 := by exact_mod_cast hdj₃
    omega
  have hd₂ : d ≤ 2 := (Nat.le_mul_of_pos_right _ (by omega)).trans hdj₂
  have hj₂ : j ≤ 2 := (Nat.le_mul_of_pos_left _ (by omega)).trans hdj₂
  have hhit (h : ℕ) (hh : 2 * j ≤ h) (hdh : d ∣ h) (hd420 : d ∣ 420)
      (hleft : (h : ℝ) * a + 2 * j * w - j * (j + 1) * d * p < 1)
      (hright : (1 : ℝ) < h * a + (h - 2 * j) * w + j * (j + 1) * d * p) : False := by
    obtain ⟨A, Z, hA, hZ, hmem⟩ := hblock h hh
    exact donor_hit_of_levBlock hP hn hdh hd420 hA hZ hmem hleft hright
  interval_cases d <;> interval_cases j <;> norm_num at hdj₂
  all_goals first
    | apply hhit 11 (by decide) (by decide) (by decide)
      all_goals norm_num at hdj ⊢
      all_goals rcases ha with ⟨hlo, hhi, rfl⟩ | ⟨hlo, hhi, rfl⟩ <;>
        linarith only [hlo, hhi, hp, hw, hdj]
    | apply hhit 10 (by decide) (by decide) (by decide)
      all_goals norm_num at hdj ⊢
      all_goals rcases ha with ⟨hlo, hhi, rfl⟩ | ⟨hlo, hhi, rfl⟩ <;>
        linarith only [hlo, hhi, hp, hw, hdj]

/-- On the first two-row donor cell, the donor prefix is strictly below the recorded floor. -/
theorem band5_twoDonor_first_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : 29 / 336 ≤ a) (ha' : a ≤ 11 / 126) :
    P (4 / 21 - a) < 1 / 126 :=
  band5_twoDonor_lt hP hn (Or.inl ⟨ha, ha', rfl⟩)

/-- On the middle two-row donor cell, the donor prefix is strictly below the strengthened floor. -/
theorem band5_middleDonor_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : 11 / 126 ≤ a) (ha' : a ≤ 5 / 56) :
    P (4 / 21 - a) < 5 / 672 :=
  band5_twoDonor_lt hP hn (Or.inr ⟨ha, ha', rfl⟩)

end Erdos361
