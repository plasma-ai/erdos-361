module

public import Erdos361.Exact.HalfExact
public import Erdos361.Exact.OuterExact
import Erdos361.Exact.ReciprocalExact
import Mathlib.Tactic.Linarith

/-!
# Exact values on every residue class near one half

For targets not divisible by six the outer bounds cover all real cutoffs
below one except the even midpoint. The reciprocal theorem handles that
cutoff. Above half, reflection uses the last integer below n - M.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The four cases for targets not divisible by six. -/
noncomputable def residueValue (c : ℝ) (n : ℕ) : ℕ :=
  let M := ⌊c * n⌋₊
  let N := n - M - 1
  if ¬ 2 ∣ n then M / 2
  else if c < 1 / 2 then M / 3 + 1
  else if c = 1 / 2 then (n / 2 + 2) / 3 + 1
  else n / 2 - N + N / 3

private theorem least_two_of_odd {n : ℕ} (h : ¬ 2 ∣ n) : 2 = leastNondivisor n := by
  have hlo := two_le_leastNondivisor n
  by_contra! he
  exact h (dvd_of_lt_leastNondivisor (by decide) (by omega))

private theorem least_three_of_even {n : ℕ} (h : 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    3 = leastNondivisor n := by
  have hlo := two_le_leastNondivisor n
  have hne : leastNondivisor n ≠ 2 := by
    intro he
    exact leastNondivisor_not_dvd (by omega : 0 < n) (he.symm ▸ h)
  by_contra! he
  exact h3 (dvd_of_lt_leastNondivisor (by decide) (by omega))

/-- The even midpoint has a different rounding rule from either side. -/
theorem half_even_midpoint :
    ∀ᶠ n in atTop, 2 ∣ n → maximumSizeReal (1 / 2) n = (n / 2 + 2) / 3 + 1 := by
  filter_upwards [maximumSizeReal_reciprocal_exact 2 (by decide), eventually_ge_atTop 3]
    with n hn hn3
  intro he
  have hq : 2 < leastNondivisor n := by
    have hlo := two_le_leastNondivisor n
    by_contra! h
    exact leastNondivisor_not_dvd (by omega : 0 < n) ((le_antisymm h hlo).symm ▸ he)
  norm_num [davisValue, Nat.not_le_of_gt hq, intervalFloor] at hn
  omega

/-- For each fixed real c between zero and one, the four non-six cases
hold with a common threshold. -/
theorem residue_exact {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ n in atTop, ¬ 6 ∣ n → maximumSizeReal c n = residueValue c n := by
  let M (n : ℕ) := ⌊c * n⌋₊
  have hM : Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le hc.le))
  have hodd : ∀ᶠ n in atTop, ¬ 2 ∣ n → maximumSizeReal c n = residueValue c n := by
    have h := outer_left (q := 2) (M := M) (by decide) hc (by norm_num; exact hc') hM
    filter_upwards [h] with n hn
    intro h2
    rw [residueValue, ite_eq_left h2]
    change intervalMaximumSize (M n) n = M n / 2
    rw [hn (least_two_of_odd h2)]
    omega
  have heven : ∀ᶠ n in atTop, 2 ∣ n → ¬ 3 ∣ n → maximumSizeReal c n = residueValue c n := by
    rcases lt_trichotomy c (1 / 2) with hl | he | hr
    · have h := outer_left (q := 3) (M := M) (by decide) hc (by norm_num; linarith) hM
      filter_upwards [h] with n hn
      intro h2 h3
      simp only [residueValue, h2, not_true_eq_false, ite_false, hl, ite_true]
      change intervalMaximumSize (M n) n = M n / 3 + 1
      rw [hn (least_three_of_even h2 h3)]
      omega
    · subst c
      filter_upwards [half_even_midpoint] with n hn
      intro h2 _
      simpa [residueValue, h2] using hn h2
    · have h := outer_right (q := 3) (M := M) (by decide) hr hc' (by norm_num; linarith) hM
      filter_upwards [h] with n hn
      intro h2 h3
      simp only [residueValue, h2, not_true_eq_false, ite_false, hr.not_gt, hr.ne']
      exact hn (least_three_of_even h2 h3)
  filter_upwards [hodd, heven] with n ho he
  intro h6
  by_cases h2 : 2 ∣ n
  · exact he h2 (by omega)
  · exact ho h2

/-- The exact expression for all targets in the open half interval. -/
noncomputable def halfValue (c : ℝ) (n : ℕ) : ℕ :=
  let M := ⌊c * n⌋₊
  if 6 ∣ n then min M (n / 2) - n / 3 + 1 + triangularInverse (n - 2 * M)
  else residueValue c n

/-- All six cases hold for every sufficiently large target at each fixed
real cutoff in the open interval, including the midpoint. -/
theorem half_all_exact {c : ℝ} (hc : 17 / 36 < c) (hc' : c < 19 / 36) :
    ∀ᶠ n in atTop, maximumSizeReal c n = halfValue c n := by
  filter_upwards [residue_exact (c := c) (by linarith) (by linarith),
    maximumSizeReal_half_exact hc hc'] with n hres h6
  by_cases hn : 6 ∣ n
  · simpa only [halfValue, ite_eq_left hn] using h6 hn
  · simpa only [halfValue, ite_eq_right hn] using hres hn

end Erdos361.Reciprocal
