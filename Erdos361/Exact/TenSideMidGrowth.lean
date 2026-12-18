module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Exact.TenSideMidGrowthCorners
import Erdos361.Exact.TenSideMidGrowthSlabs
import all Erdos361.UpperBound.Rows.Row26.LeftGrowth
import Erdos361.UpperBound.Rows.Row3.Doubling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The doubled prefix in the middle of the order-thirteen ramp -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- The fixed-order alternatives all give strict bounds. Growth in
the doubled window leaves at least the required prefix mass. -/
theorem ten_side_mid_growth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideMidRamp U S P a s)
    (ha₀ : 91 / 1650 ≤ a) (ha₁ : a ≤ 63 / 1000) (hfit : 6 * s - 1 ≤ 15 * a) :
    2 * windowMass P a (s - 3 * a) ≤ windowMass P a (2 * (s - 3 * a)) ∧
      P s ≤ 7 * a / 8 + P (s - 4 * a) := by
  have hD := D.hS.mono fun _ hn => hn.1
  have hs₀ := D.hl
  have hs₁ := D.hu
  have ha : 0 < a := by linarith
  have h02 := D.hp s (s - 2 * a) (by linarith) (by linarith) (by linarith)
  have h11 := D.hp (s - a) (s - a) (by linarith) (by linarith) (by linarith)
  have h1w := D.hp (s - a) (2 * (s - 3 * a)) (by linarith) (by linarith) (by linarith)
  have hsum : P s ≤ a / 2 + windowMass P a (s - a) + P (s - 3 * a) := by
    simp only [windowMass] at h02 ⊢
    rw [show s - 2 * a - a = s - 3 * a by ring] at h02
    rw [show s - a - a = s - 2 * a by ring]
    linarith
  rcases Row3.doubled_dichotomy (q := s - 3 * a) D.hP ha hD (by linarith) (by linarith) with
    hgrow | ⟨e, B, he, heD, hB₀, hw, hprefix, -, htail, -, hrep⟩
  · refine ⟨hgrow, ?_⟩
    rw [windowMass, show s - 3 * a - a = s - 4 * a by ring] at hgrow
    linarith
  exfalso
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  have : NeZero e := ⟨he.ne'⟩
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, hB₀⟩
  have hj' : B.card ≤ e := by simpa using Finset.card_le_univ B
  have hp := hprefix (s - 3 * a) (by linarith) le_rfl
  set ρ : ℝ := (B.card : ℝ) / e with hρ
  set η : ℝ := (1 : ℝ) / e with hη
  have hp' : P (s - 3 * a) ≤ ρ * (s - 4 * a) := by
    rw [hρ, div_mul_eq_mul_div, le_div_iff₀ hepos]
    linarith
  have hw' : (2 * ρ - η) * a ≤ windowMass P a (2 * (s - 3 * a)) := by
    have hjcast : ((2 * B.card - 1 : ℕ) : ℝ) = 2 * B.card - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have heq : (2 * ρ - η) * a = (2 * B.card - 1) * a / e := by
      rw [hρ, hη]
      field_simp
    rw [hjcast, mul_comm (e : ℝ)] at hw
    rw [heq, div_le_iff₀ hepos]
    exact hw
  by_cases hexc : (e = 8 ∨ e = 9 ∨ e = 13) ∧ B.card = 2
  · obtain ⟨hexc, hB⟩ := hexc
    rcases or_assoc.mpr hexc with h89 | h13
    · exact Row26.growth_pair_small_false D.hP hD h89 hB₀ hB ha.le (by linarith)
        (by linarith) htail hrep
    subst e
    rcases le_total a (597 / 10000) with ha' | ha'
    · rw [hρ, hB] at hp'
      norm_num at hp'
      linarith [D.hm]
    exact ten_side_mid_growth_thirteen D ha' ha₁ hB hB₀ htail hrep
  have hz : windowMass P a (s - a) ≤ min (1 / 4) (1 / 2 - (2 * ρ - η)) * a := by
    rw [min_mul_of_nonneg _ _ ha.le]
    exact le_min (by linarith) (by linarith)
  have hlt := ten_side_mid_growth_lt hs₀ hs₁.le ha₀ ha₁ heD hj hj' hexc
  exact D.hm.not_lt (lt_of_le_of_lt (by linarith only [hsum, hz, hp']) hlt)

end Erdos361.Reciprocal
