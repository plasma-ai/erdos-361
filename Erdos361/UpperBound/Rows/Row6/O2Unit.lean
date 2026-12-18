module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.Rows.Row6.O2UnitCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The O2 donor of type `(1,1)`

The donor's own dense triple supplies the floor on its mass. The ninth and tenth blocks
place it in one of the seven parameter-one cells, whose rows hold for the same donor. -/

@[expose] public section

open Filter

namespace Erdos361.Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A positive step-one, parameter-one donor is incompatible with excess on O2. -/
theorem profile_le_o2_of_one_one (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 16 / 147)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 1)
    (hp : 0 < P (37 / 84 - 3 * a)) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  let p := P (37 / 84 - 3 * a)
  let w := D.b - a
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have rows : O2UnitRows P a p w := o2_unit_rows hP h420 (by linarith) D hd hk hp
  have hp₀ : 0 ≤ p := hp.le
  have hW : w ≤ 37 / 84 - 4 * a := by dsimp [w]; linarith [D.b_le]
  have hspan₁ := D.span
  have hspan₂ := D.span_hi
  rw [hd, hk] at hspan₁ hspan₂
  norm_num at hspan₁ hspan₂
  change p ≤ w at hspan₁
  replace hspan₂ : w ≤ 2 * p := (sub_le_iff_le_add).mpr hspan₂
  have htriple := rows.three (37 / 84) (37 / 84 - a) (37 / 84 - 2 * a)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hs : windowMass P a (37 / 84) + windowMass P a (37 / 84 - a) +
      windowMass P a (37 / 84 - 2 * a) = P (37 / 84) - p := by
    simp only [windowMass, p, show (37 / 84 : ℝ) - a - a = 37 / 84 - 2 * a by ring,
      show (37 / 84 : ℝ) - 2 * a - a = 37 / 84 - 3 * a by ring]
    ring
  have hf : 3 / 28 - a ≤ p := by linarith
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hk' : D.toPrefixDonor.k = 1 := hk
  have hno {h : ℕ} (hh : 2 ≤ h) :=
    D.toPrefixDonor.no_straddle_of_dvd hP (h := h)
      (by simpa only [hk', mul_one] using hh)
      (by rw [hd']; exact one_dvd _)
      (Filter.Eventually.of_forall fun n => by rw [hd']; exact one_dvd n)
  have hleft : D.toPrefixDonor.left 9 < 1 := by
    norm_num [A10.PrefixDonor.left, hd', hk']
    change 9 * a + 2 * w - 2 * p < 1
    linarith
  have hright : 1 < D.toPrefixDonor.right 10 := by
    norm_num [A10.PrefixDonor.right, hd', hk']
    change 1 < 10 * a + 8 * w + 2 * p
    linarith
  have h₉block := le_of_not_gt fun h => hno (h := 9) (by norm_num) ⟨hleft, h⟩
  have h₁₀block := le_of_not_gt fun h => hno (h := 10) (by norm_num) ⟨h, hright⟩
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at h₉block h₁₀block
  change 9 * a + 7 * w + 2 * p ≤ 1 at h₉block
  change 1 ≤ 10 * a + 2 * w - 2 * p at h₁₀block
  exact hexcess.not_ge (o2_unit_certificate rows ha₂ hp₀ hf hspan₁ hspan₂ hW h₉block h₁₀block)

end Erdos361.Row6
