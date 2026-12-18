module

public import Erdos361.Exact.MiddleClosed
public import Erdos361.Exact.EighthTable
public import Erdos361.Exact.EarlyTable
public import Erdos361.Exact.FourthSevenReal
public import Erdos361.Exact.ReciprocalExact
public import Erdos361.Exact.ComplementExact
import Erdos361.Exact.SquareRootCases
import Erdos361.Exact.SquareRootFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A direct count at every cutoff from 37/150 through 113/150 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The first column uses the floor at the smaller cutoff. The second
uses the floor at its reflection, even when the product is an integer. -/
noncomputable def middleDirectCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if 2 / 5 ≤ s then middleClosedCounts s n
  else if 3 / 8 ≤ s then eighthCounts s n
  else if 8 / 27 ≤ s then thirdRangeCounts s n
  else if 1 / 4 < s then earlyCounts s n
  else if s = 1 / 4 then
    (davisValue 4 n (n / 4), complementValue 4 n ⌊(1 - 1 / 4 : ℝ) * n⌋₊)
  else if 60 ∣ n then
    let M := ⌊s * n⌋₊
    (M - n / 5 + 2 + triangularInverse (n - 4 * M + 5), 3 * n / 10 + 1)
  else (outerValue s n, outerValue (1 - s) n)

theorem middle_direct {s : ℝ} (hl : 37 / 150 ≤ s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n in atTop,
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = middleDirectCounts s n := by
  rcases le_or_gt (2 / 5) s with h | h
  · simpa only [middleDirectCounts, ite_eq_left h] using middle_closed h hu
  simp only [middleDirectCounts, ite_eq_right h.not_ge]
  rcases le_or_gt (3 / 8) s with ht | ht
  · simpa only [ite_eq_left ht] using eighth_table ht h
  simp only [ite_eq_right ht.not_ge]
  rcases le_or_gt (8 / 27) s with he | he
  · filter_upwards [third_range (by linarith) ht] with n hc
    rw [ite_eq_left he]
    exact hc (Or.inl he)
  simp only [ite_eq_right he.not_ge]
  rcases lt_trichotomy (1 / 4) s with hs | hs | hs
  · simpa only [ite_eq_left hs] using early_table hs he
  · subst s
    filter_upwards [maximumSizeReal_reciprocal_exact 4 (by decide),
      maximumSizeReal_complement_exact 4 (by decide)] with n hr hc
    simp only [Nat.cast_ofNat] at hr hc
    simp only [lt_self_iff_false, ite_false, ite_true, hr, hc]
  filter_upwards [fourth_seven_real (by linarith) hs] with n hc
  simpa only [ite_eq_right hs.not_gt, ite_eq_right hs.ne, ite_eq_right hl.not_gt]
    using hc (fun h => (hl.not_gt h).elim)

theorem square_root_middle_direct {s : ℝ} (hl : 37 / 150 ≤ s) (hu : s ≤ 1 / 2) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) := by
  rcases le_or_gt (2 / 5) s with h | h
  · exact square_root_middle_closed h hu
  rcases le_or_gt (3 / 8) s with ht | ht
  · exact square_root_eighth_table ht h
  rcases le_or_gt (8 / 27) s with he | he
  · simpa only [he, true_or] using square_root_third_range (by linarith) ht
  rcases lt_trichotomy (1 / 4) s with hs | hs | hs
  · exact square_root_early_table hs he
  · subst s
    simpa only [Nat.cast_ofNat] using
      And.intro (square_root_reciprocal 4 (by decide)) (square_root_complement 4 (by decide))
  exact square_root_fourth hl hs

noncomputable def middleDirectValue (c : ℝ) (n : ℕ) : ℕ :=
  if c ≤ 1 / 2 then (middleDirectCounts c n).1 else (middleDirectCounts (1 - c) n).2

/-- One fixed real cutoff, with no divisibility hypothesis on the target. -/
theorem middle_direct_real {c : ℝ} (hl : 37 / 150 ≤ c) (hu : c ≤ 113 / 150) :
    (∀ᶠ n in atTop, maximumSizeReal c n = middleDirectValue c n) ∧
      SquareRootBound c (fun _ => True) := by
  rcases le_or_gt c (1 / 2) with h | h
  · refine ⟨?_, (square_root_middle_direct hl h).1⟩
    filter_upwards [middle_direct hl h] with n hc
    simpa only [middleDirectValue, ite_eq_left h] using congrArg Prod.fst hc
  have hs : 37 / 150 ≤ 1 - c := by linarith
  have ht : 1 - c ≤ 1 / 2 := by linarith
  constructor
  · filter_upwards [middle_direct hs ht] with n hc
    simpa only [middleDirectValue, ite_eq_right h.not_ge, sub_sub_cancel] using congrArg Prod.snd hc
  simpa only [sub_sub_cancel] using (square_root_middle_direct hs ht).2

end Erdos361.Reciprocal
