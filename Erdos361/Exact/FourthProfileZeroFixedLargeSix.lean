module

public import Erdos361.Exact.FourthProfileZeroData
import Erdos361.UpperBound.Rows.Row0.PureWindow
import Erdos361.UpperBound.Rows.Row0Ranges.FixedMiddleUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The physical sixfold bound at equality at seven thirtieths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row0Ranges

/-- Of the five exceptional ranks in the sixfold comparison, only
order sixteen can exceed one sixth of the minimum. -/
theorem fourth_zero_physical_six {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : FourthZeroData U S P a)
    (hlo : 19 / 330 ≤ a) (hhi : a ≤ 19 / 240) :
    windowMass P a (7 / 30 - a) ≤ max (a / 6) ((7 / 30 + a - 1 / 8) / 16) := by
  let z := windowMass P a (7 / 30 - a)
  by_contra hn
  have hbad := lt_of_not_ge hn
  have h₆ : a / 6 < z := (le_max_left _ _).trans_lt hbad
  have h₁₆ : (7 / 30 + a - 1 / 8) / 16 < z := (le_max_right _ _).trans_lt hbad
  have ha : 0 < a := by linarith
  obtain ⟨e, r, H⟩ := Row0.exists_pure_window_bounds D.hP D.hd ha (h := 6) (t := 7 / 30 - a)
    (ray := fun _ => False) (by linarith) (by decide) (by norm_num; linarith)
    (by simpa [z] using h₆) (fun _ he _ => he.elim)
  have hE : (0 : ℝ) < e := Nat.cast_pos.mpr H.order_pos
  have hz : (e : ℝ) * a < e * (6 * z) :=
    mul_lt_mul_of_pos_left (by linarith only [h₆]) hE
  have hpack : (e : ℝ) * z ≤ r * a :=
    H.packing.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
  have hsur : e < 6 * r := by
    by_contra! hn
    have hmul := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hn : (6 : ℝ) * r ≤ e) ha.le
    nlinarith only [hmul, hz, hpack]
  have heven := H.rank_even (by decide)
  have hmod := Nat.mod_lt e (by decide : 0 < 2)
  have hr := H.rank_pos
  have hCoeff : 6 * r ≤ e + 3 := by omega
  have hD : 6 * ((r : ℝ) * a - e * z) < 3 * a := by
    have hmul := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hCoeff : (6 : ℝ) * r ≤ e + 3) ha.le
    nlinarith only [hmul, hz]
  have hplain : 2 * ((r : ℝ) * a - e * z) < a := by linarith only [hD]
  by_cases hroom : e < r + 6 * (r - 1)
  · have hcost := H.paired hroom (by change (r : ℝ) * a - e * z < a; linarith only [hD, ha])
    change 1 ≤ (6 + 1 : ℝ) * (7 / 30 - a - a) + 6 * ((r : ℝ) * a - e * z) at hcost
    linarith only [hcost, hD, hlo]
  rcases sixfold_extra_ranks H.order_omits hr heven hsur hroom with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := H.rank_nine rfl (by decide)
    omega
  · have hcost := H.forced 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) hplain
    change 1 ≤ (8 : ℝ) * (7 / 30 - a - a + ((3 : ℝ) * a - 16 * z)) at hcost
    linarith only [hcost, h₁₆]
  · have hcost := H.forced 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) hplain
    change 1 ≤ (8 : ℝ) * (7 / 30 - a - a + ((3 : ℝ) * a - 17 * z)) at hcost
    linarith only [hcost, h₁₆, hhi, hlo, h₆]
  · have hcost := H.forced 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) hplain
    change 1 ≤ (8 : ℝ) * (7 / 30 - a - a + ((4 : ℝ) * a - 23 * z)) at hcost
    linarith only [hcost, h₁₆, hhi, hlo, h₆]
  · have hcost := H.forced 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) hplain
    change 1 ≤ (7 : ℝ) * (7 / 30 - a - a + ((5 : ℝ) * a - 29 * z)) at hcost
    linarith only [hcost, h₁₆, hhi, hlo, h₆]

end Erdos361.Reciprocal
