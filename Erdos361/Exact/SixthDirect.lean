module

public import Erdos361.Exact.MiddleDirect
public import Erdos361.Exact.FourthTableComplete
public import Erdos361.Exact.FifthTable
public import Erdos361.Exact.SmallDirect
import Erdos361.UpperBound.LargeCutoff
import Mathlib.Tactic.Linarith

/-! # The direct formula through the fifth band and outside multiples of 420 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At a reciprocal endpoint use the inclusive formula for the first
column and the complementary formula for the second. -/
noncomputable def sixthCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if 37 / 150 ≤ s then middleDirectCounts s n
  else if 1 / 5 < s then fourthCounts s n
  else if s = 1 / 5 then
    (davisValue 5 n (n / 5), complementValue 5 n ⌊(1 - 1 / 5 : ℝ) * n⌋₊)
  else if 1 / 6 < s then fifthCounts s n
  else if s = 1 / 6 then
    (davisValue 6 n (n / 6), complementValue 6 n ⌊(1 - 1 / 6 : ℝ) * n⌋₊)
  else smallCounts s n

theorem sixth_direct {s : ℝ} (hl : 1 / 6 ≤ s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n in atTop, (maximumSizeReal s n, maximumSizeReal (1 - s) n) = sixthCounts s n := by
  rcases le_or_gt (37 / 150) s with h | h
  · simpa only [sixthCounts, ite_eq_left h] using middle_direct h hu
  simp only [sixthCounts, ite_eq_right h.not_ge]
  rcases lt_trichotomy (1 / 5) s with hs | hs | hs
  · simpa only [ite_eq_left hs] using fourth_complete hs (by linarith)
  · subst s
    filter_upwards [maximumSizeReal_reciprocal_exact 5 (by decide),
      maximumSizeReal_complement_exact 5 (by decide)] with n hr hc
    simp only [Nat.cast_ofNat] at hr hc
    simp only [lt_self_iff_false, ite_false, ite_true, hr, hc]
  simp only [ite_eq_right hs.not_gt, ite_eq_right hs.ne]
  rcases hl.eq_or_lt with ht | ht
  · subst s
    filter_upwards [maximumSizeReal_reciprocal_exact 6 (by decide),
      maximumSizeReal_complement_exact 6 (by decide)] with n hr hc
    simp only [Nat.cast_ofNat] at hr hc
    simp only [lt_self_iff_false, ite_false, ite_true, hr, hc]
  simpa only [ite_eq_left ht] using fifth_table ht hs

theorem square_root_sixth_direct {s : ℝ} (hl : 1 / 6 ≤ s) (hu : s ≤ 1 / 2) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) := by
  rcases le_or_gt (37 / 150) s with h | h
  · exact square_root_middle_direct h hu
  rcases lt_trichotomy (1 / 5) s with hs | hs | hs
  · exact square_root_fourth_complete hs (by linarith)
  · subst s
    simpa only [Nat.cast_ofNat] using
      And.intro (square_root_reciprocal 5 (by decide)) (square_root_complement 5 (by decide))
  rcases hl.eq_or_lt with ht | ht
  · subst s
    simpa only [Nat.cast_ofNat] using
      And.intro (square_root_reciprocal 6 (by decide)) (square_root_complement 6 (by decide))
  exact square_root_fifth_table ht hs

noncomputable def sixthValue (c : ℝ) (n : ℕ) : ℕ :=
  if 1 ≤ c then ⌊c * n⌋₊ - (n + 1) / 2
  else if c ≤ 1 / 2 then (sixthCounts c n).1
  else (sixthCounts (1 - c) n).2

/-- Every target, including the two endpoints and all rational switches. -/
theorem sixth_direct_real {c : ℝ} (hl : 1 / 6 ≤ c) (hu : c ≤ 5 / 6) :
    (∀ᶠ n in atTop, maximumSizeReal c n = sixthValue c n) ∧
      SquareRootBound c (fun _ => True) := by
  have ht : ¬ 1 ≤ c := by linarith
  rcases le_or_gt c (1 / 2) with h | h
  · refine ⟨?_, (square_root_sixth_direct hl h).1⟩
    filter_upwards [sixth_direct hl h] with n hc
    simpa only [sixthValue, ite_eq_right ht, ite_eq_left h] using congrArg Prod.fst hc
  have hs : 1 / 6 ≤ 1 - c := by linarith
  have hb : 1 - c ≤ 1 / 2 := by linarith
  constructor
  · filter_upwards [sixth_direct hs hb] with n hc
    simpa only [sixthValue, ite_eq_right ht, ite_eq_right h.not_ge, sub_sub_cancel] using
      congrArg Prod.snd hc
  simpa only [sub_sub_cancel] using (square_root_sixth_direct hs hb).2

end Erdos361.Reciprocal
