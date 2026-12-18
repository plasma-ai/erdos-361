module

public import Erdos361.Exact.QuarterBridgeRows
import Erdos361.Exact.FourSmall
import Erdos361.UpperBound.Rows.Row18.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The remaining four-window range for small minima -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem quarter_bridge_low {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hs0 : 5 / 12 ≤ s) (hs1 : s < 4 / 9) (has : a < s / 4)
    (hmass : P s = s / 4) :
    13 / 30 ≤ s ∧ (2 - 3 * s) / 7 ≤ a ∧ a ≤ s - 1 / 3 ∧ s < 5 * a := by
  have hs : 0 < s := by linarith
  have hpos : 0 < ⌈s / a⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlow := Nat.le_ceil (s / a)
  have hhigh := Nat.ceil_lt_add_one (by positivity : 0 ≤ s / a)
  rw [hK, Nat.cast_succ] at hlow hhigh
  have haK := (div_le_iff₀ ha).mp hlow
  have hKa := (lt_div_iff₀ ha).mp (lt_of_add_lt_add_right hhigh)
  have hroom : ((K : ℝ) - 1) * a ≤ 3 * s - 1 := by
    by_contra! h
    have h30 := hS.mono fun _ hn => And.intro ((by decide : 30 ∣ 210).trans hn.1) hn.2
    have hcap := Row18.profile_le_right hP (hS.mono fun _ hn => hn.1)
      (by norm_num : (5 : ℝ) / 12 ≤ 4 / 9) le_rfl ha
    linarith [four_small_growth hP h30 ha hKa haK h hmass.ge (by linarith : s < 4 / 9)]
  have hk : 4 ≤ K := by
    by_contra! h
    have h' : (K : ℝ) ≤ 3 := by exact_mod_cast (show K ≤ 3 by omega)
    linarith [mul_le_mul_of_nonneg_right h' ha.le]
  have hk' : K ≤ 6 := by
    by_contra! h
    have h' : (7 : ℝ) ≤ K := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' ha.le]
  have hp : QuarterBridgePair P a := by
    intro u v hu hv hb
    exact four_small_right_pair hP hS ha (by linarith : 2 / 5 ≤ s) hs1 hmass.ge
      hu hv hb (by linarith)
  have hbound : 2 - 3 * s ≤ K * a + 3 * a := by
    by_contra! h
    exact quarter_bridge_rows hP (hS.mono fun _ hn => (by decide : 2 ∣ 210).trans hn.1)
      ha hp hk hk' hKa (by linarith) hs1 hmass (by linarith) h
  have he : K = 4 := by
    by_contra h
    have h' : (5 : ℝ) ≤ K := by exact_mod_cast (show 5 ≤ K by omega)
    linarith [mul_le_mul_of_nonneg_right h' ha.le]
  rw [he] at hroom hbound haK
  push_cast at hroom hbound haK
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Erdos361.Reciprocal
