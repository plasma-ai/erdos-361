module

public import Erdos361.Exact.ThirteenJoinData
import Erdos361.Exact.ThirteenJoinGrowthScore
import all Erdos361.UpperBound.Rows.Row21.LeftGrowth
import all Erdos361.UpperBound.Rows.Row26.G27Growth
import Erdos361.UpperBound.Rows.Row3.Doubling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict doubling at eleven thirty-sixths

Below the slope 4/13, the finite quotient estimate at 7/23
is strict when moved to 11/36. Higher ranks are bounded directly
by the doubled window. At rank two modulo thirteen the nonzero
label has a lower cutoff from the doubled tail.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

private theorem fixed_growth_strict {a : ℝ} {e j : ℕ} (ha : 59 / 1050 ≤ a)
    (hb : a ≤ 631 / 10000) (he : 0 < e) (heD : ¬e ∣ 4620)
    (hj : 1 ≤ j) (hj' : j ≤ e) (hex : ¬ (e = 13 ∧ j = 2)) :
    a / 2 + min (1 / 4) (1 / 2 - (2 * ((j : ℝ) / e) - 1 / e)) * a +
      ((j : ℝ) / e) * (11 / 36 - 4 * a) < 1 / 18 := by
  rcases lt_or_ge ((j : ℝ) / e) (4 / 13) with h | h
  · have hbase := G27.fixed_growth_le le_rfl (by norm_num) ha hb heD hj hj' hex
    unfold Row26.bound at hbase
    linarith only [hbase, h]
  have he₈ : 8 ≤ e := by
    by_contra! hlt
    interval_cases e <;> norm_num at heD
  have ha₀ : 0 ≤ a := by linarith
  have hη : (1 : ℝ) / e ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he₈)
  have hηa := mul_le_mul_of_nonneg_right hη ha₀
  have hρ := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * a - (11 / 36 - 4 * a) by linarith)
  have hmin := mul_le_mul_of_nonneg_right
    (min_le_right (1 / 4 : ℝ) (1 / 2 - (2 * ((j : ℝ) / e) - 1 / e))) ha₀
  linarith only [ha, hηa, hρ, hmin]

/-- The growth comparison excludes equality throughout the seventh scale range. -/
theorem thirteen_join_growth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : ThirteenJoinData U S P a)
    (ha : 59 / 1050 ≤ a) (hb : a ≤ 631 / 10000) (hp : WindowPairCapUpTo P a (11 / 36)) :
    False := by
  have hP := D.hP
  have hm := D.hm
  have ha₀ := D.ha
  let q := 11 / 36 - 3 * a
  have hq : a ≤ q := by dsimp [q]; linarith
  have hq₀ := ha₀.le.trans hq
  have hspan : q - a = 11 / 36 - 4 * a := by dsimp [q]; ring
  obtain ⟨hX, hsum⟩ := Row21.firstThree_profile (s := 11 / 36) (by norm_num) le_rfl
    (by linarith) (by linarith) hp
  change P (11 / 36) ≤ a / 2 + windowMass P a (11 / 36 - a) + P q at hsum
  have hXY := hp (11 / 36 - a) (2 * q) (by linarith) (by linarith) (by linarith)
    (by dsimp [q]; linarith) (by dsimp [q]; linarith)
  rcases Row3.doubled_dichotomy hP ha₀ D.hD hq₀ (by dsimp [q]; linarith) with hgrow |
    ⟨e, B, he, heD, hB₀, hY, hprefix, hmiss, htail, hlab, -⟩
  · have hw : windowMass P a q = P q - P (11 / 36 - 4 * a) := by rw [windowMass, hspan]
    linarith only [hX, hsum, hXY, hgrow, hw, thirteen_join_growth_score D ha hb, hm]
  by_cases hex : e = 13 ∧ B.card = 2
  · obtain ⟨rfl, hj⟩ := hex
    obtain ⟨r, hr, rfl⟩ : ∃ r, r ≠ 0 ∧ B = {0, r} := by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB₀
      rcases hB₀ with rfl | rfl
      · exact ⟨v, huv.symm, rfl⟩
      · exact ⟨u, huv, Finset.pair_comm _ _⟩
    have hf := Row21.thirteen_growth_floor hP hr hq₀ ha₀ hmiss htail
    have hp' := Row21.thirteen_growth_prefix hP hr hq hq₀ hlab hf
    rw [max_eq_right (show 0 ≤ q - (1 - 2 * q) / 10 by linarith only [hspan, hb])] at hp'
    linarith only [hsum, hp', hspan, hX, hb, hm]
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, hB₀⟩
  have hj' : B.card ≤ e := by
    let _ : NeZero e := ⟨he.ne'⟩
    simpa using Finset.card_le_univ B
  have hw : P q ≤ ((B.card : ℝ) / e) * (11 / 36 - 4 * a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ heR, ← hspan]
    exact hprefix q hq le_rfl
  have hY' : (2 * ((B.card : ℝ) / e) - 1 / e) * a ≤ windowMass P a (2 * q) := by
    apply (mul_le_mul_iff_of_pos_right heR).mp
    rw [show (2 * ((B.card : ℝ) / e) - 1 / e) * a * e = (2 * B.card - 1) * a by field_simp]
    simpa only [Nat.cast_sub (by omega : 1 ≤ 2 * B.card), Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat, mul_comm (e : ℝ)] using hY
  have hz : windowMass P a (11 / 36 - a) ≤
      min (1 / 4) (1 / 2 - (2 * ((B.card : ℝ) / e) - 1 / e)) * a := by
    rw [min_mul_of_nonneg _ _ ha₀.le]
    exact le_min (by linarith only [hX]) (by linarith only [hXY, hY'])
  linarith only [hm, hsum, hw, hz, fixed_growth_strict ha hb he heD hj hj' hex]

end Erdos361.Reciprocal
