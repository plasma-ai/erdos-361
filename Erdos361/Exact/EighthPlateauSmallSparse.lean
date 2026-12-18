module

public import Erdos361.Exact.EighthPlateauSmallProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Short retained prefixes on the plateau above three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A prefix of length between 67/1000 and 7/50 cannot make up
the deficit left by a quarter charge on the rest of the interval. -/
private theorem eighth_plateau_cost (hp : Row17.SparsePrefix P (2 / 5))
    {t : ℝ} (hl : 67 / 1000 ≤ t) (hu : t ≤ 7 / 50) : P t < t / 4 - 1 / 80 := by
  have hden : 53 / 50 ≤ 1 + t - t ^ 2 / 4 := by
    nlinarith only [hl, mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hu)]
  refine (hp t (by linarith) (by linarith)).trans_lt ?_
  unfold Row17.prefixCap
  apply (div_lt_iff₀ (by linarith : 0 < 1 + t - t ^ 2 / 4)).mpr
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hden (by linarith))
  nlinarith only [hl, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-- The untrimmed count works near zero and on the middle part
of each of the next five ranges. -/
private theorem eighth_plateau_untrimmed (D : EighthPlateauData U S P a s)
    (hc : WindowPairCap P a) (hp : Row17.SparsePrefix P (2 / 5)) (k : ℕ)
    (hg : 8 / 15 ≤ (2 * (k : ℝ) - 1) * a)
    (hl : 67 / 1000 ≤ 23 / 60 - k * a) (hu : 23 / 60 - k * a ≤ 7 / 50) : False := by
  have hw := eighth_plateau_fixed D hc k le_rfl (by linarith)
  linarith [eighth_plateau_cost hp hl hu]

/-- Near the transition between consecutive counts, trim the top
until the reversed pairs fit. Use a fixed upper bound on the prefix. -/
private theorem eighth_plateau_trimmed (D : EighthPlateauData U S P a s)
    (hc : WindowPairCap P a) (hp : Row17.SparsePrefix P (2 / 5)) (k : ℕ) (u : ℝ)
    (hg : (2 * (k : ℝ) - 1) * a ≤ 8 / 15)
    (hl : 1 / 20 ≤ u) (hu : u ≤ 2 / 5) (he : 1 / 4 - (2 * k + 1) * a / 4 ≤ u)
    (hq : Row17.prefixCap u < (k - 1) * a / 4 - 1 / 20) : False := by
  let t := 1 / 4 + (2 * k - 1) * a / 4
  have hw := eighth_plateau_fixed D hc k (show t ≤ 23 / 60 by unfold t; linarith)
    (by unfold t; linarith)
  have hs := (profile_monotone D.hP.toIsProfile
    (show t - k * a ≤ u by unfold t; linarith)).trans (hp u hl hu)
  unfold t at *
  linarith

/-- Near zero, round the number of periods to leave a prefix near
one twelfth. From 3/100 to 1/19, six to ten windows suffice. -/
theorem eighth_plateau_low (D : EighthPlateauData U S P a s)
    (hc : WindowPairCap P a) (hp : Row17.SparsePrefix P (2 / 5))
    (hu : a < 1 / 19) : False := by
  have ha := D.ha
  rcases le_or_gt a (3 / 100) with h | h
  · let k := ⌊(3 / 10 + a / 2) / a⌋₊
    have hl : k * a ≤ 3 / 10 + a / 2 :=
      (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
    have hh : 3 / 10 + a / 2 < (k + 1) * a :=
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
    apply eighth_plateau_untrimmed D hc hp k <;> linarith
  rcases le_or_gt a (63 / 2000) with h₁ | h₁
  · apply eighth_plateau_untrimmed D hc hp 10 <;> push_cast <;> linarith
  rcases le_or_gt a (7 / 200) with h₂ | h₂
  · apply eighth_plateau_untrimmed D hc hp 9 <;> push_cast <;> linarith
  rcases le_or_gt a (8 / 225) with h₃ | h₃
  · apply eighth_plateau_trimmed D hc hp 8 (51 / 500) <;>
      norm_num [Row17.prefixCap] <;> linarith
  rcases le_or_gt a (39 / 1000) with h₄ | h₄
  · apply eighth_plateau_untrimmed D hc hp 8 <;> push_cast <;> linarith
  rcases le_or_gt a (1 / 25) with h₅ | h₅
  · exact eighth_plateau_project D hc hp (.inl ⟨h₄.le, h₅⟩)
  rcases le_or_gt a (8 / 195) with h₆ | h₆
  · apply eighth_plateau_trimmed D hc hp 7 (1 / 10) <;>
      norm_num [Row17.prefixCap] <;> linarith
  rcases le_or_gt a (9 / 200) with h₇ | h₇
  · apply eighth_plateau_untrimmed D hc hp 7 <;> push_cast <;> linarith
  rcases le_or_gt a (47 / 1000) with h₈ | h₈
  · exact eighth_plateau_project D hc hp (.inr ⟨h₇.le, h₈⟩)
  rcases le_or_gt a (8 / 165) with h₉ | h₉
  · apply eighth_plateau_trimmed D hc hp 6 (389 / 4000) <;>
      norm_num [Row17.prefixCap] <;> linarith
  apply eighth_plateau_untrimmed D hc hp 6 <;> push_cast <;> linarith

/-- With five windows, use the sparse prefix bound until the
physical width above the minimum suffices. -/
theorem eighth_plateau_five (D : EighthPlateauData U S P a s)
    (hc : WindowPairCap P a) (hp : Row17.SparsePrefix P (2 / 5))
    (hl : 5 / 81 ≤ a) (hu : a < 1 / 15) : False := by
  rcases le_or_gt a (79 / 1250) with h₂ | h₂
  · apply eighth_plateau_untrimmed D hc hp 5 <;> push_cast <;> linarith
  have hw := eighth_plateau_fixed D hc 5 le_rfl (by push_cast; linarith)
  push_cast at hw
  rcases le_total (23 / 60 - 5 * a) a with h₁ | h₁
  · linarith [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ h₁]
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl
  linarith [profile_sub_le D.hP.toIsProfile h₁]

/-- With four windows above three fortieths, the sites above
the minimum cannot carry the required prefix mass. -/
theorem eighth_plateau_four (D : EighthPlateauData U S P a s)
    (hc : WindowPairCap P a) (hl : 3 / 40 ≤ a) (hu : a < 1 / 12) : False := by
  let t := min s (1 / 4 + 7 * a / 4)
  have ht : t ≤ s := min_le_left _ _
  have ht' : t ≤ 1 / 4 + 7 * a / 4 := min_le_right _ _
  have hw := eighth_plateau_reverse D hc D.ha.le 4 ht (by push_cast; linarith)
  push_cast at hw
  have h₀ := D.hu
  rcases le_total (t - 4 * a) a with he | he
  · rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ he] at hw
    unfold t at hw
    rw [min_def] at hw
    split_ifs at hw <;> linarith
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl
  linarith [profile_sub_le D.hP.toIsProfile he]

end Erdos361.Reciprocal
