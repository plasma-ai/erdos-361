module

public import Erdos361.Exact.FifthProfileTopsLayer
import Erdos361.Exact.FifthProfileTopsRank
import Erdos361.Exact.FifthProfileTopsSeventeen
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Missing orders with a full zero class at the fifth join -/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

/-- A full zero class at a missing order gives rank bounds at every
height. Integrating them excludes the required mass at the join. -/
theorem fifth_profile_tops_full {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} (D : FifthProfileData U S P a s)
    (ha : a = 0) (hl : 16 ≤ e) (hu : e ≤ 74) (hex : ∀ᶠ n in U, e ∣ leastPositive (S n))
    (htail : LabelTail U S e 0 0) (hsparse : FifthSparseBelow U S e) : False := by
  have he : 0 < e := by omega
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (by norm_num : (0 : ℝ) ≤ 4 / 21) e
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  have hcap (r : ZMod e) : μ r ≤ 4 / 21 := by
    have h := labelMass_le_width he D.hP (by norm_num) hL r
    rw [ha, sub_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 4 / 21)] at h
    exact h
  have hrank (h : ℕ) (hh : 5 ≤ h) := fifth_profile_tops_layer D ha hex htail hsparse hL hb hh
  have hlt : ∑ r, μ r < e * (1 / 42) := by
    by_cases h17 : e = 17
    · subst e
      have h₁ := hrank 16 (by decide)
      have h₂ := hrank 8 (by decide)
      have h₃ := hrank 6 (by decide)
      have h₄ := hrank 5 (by decide)
      simp only [Nat.cast_ofNat, max_eq_right (show (0 : ℝ) ≤ 4 / 21 - 1 / 16 by norm_num)] at h₁
      simp only [Nat.cast_ofNat, max_eq_right (show (0 : ℝ) ≤ 4 / 21 - 1 / 8 by norm_num)] at h₂
      simp only [Nat.cast_ofNat, max_eq_right (show (0 : ℝ) ≤ 4 / 21 - 1 / 6 by norm_num)] at h₃
      simp only [Nat.cast_ofNat, max_eq_left (show (4 / 21 : ℝ) - 1 / 5 ≤ 0 by norm_num)] at h₄
      rw [Nat.cast_ofNat]
      exact fifth_profile_tops_seventeen D.hP hL hb htail hcap h₁ h₂ h₃ h₄
    exact fifth_profile_tops_rank hl hu h17 μ (labelMass_nonneg hL) hcap
      (fun h hh _ => hrank h hh)
  rw [sum_labelMass D.hP.toIsProfile hL] at hlt
  exact hlt.not_ge (mul_le_mul_of_nonneg_left D.hj (Nat.cast_nonneg e))

end Erdos361.Reciprocal
