module

public import Erdos361.Exact.TenSideSmallData
import Erdos361.Certificates.Row26Left.RectanglesTop
import Erdos361.UpperBound.Rows.T5b.Lev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A strict translated Lev score at the top of the left rectangles -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.LevBranches

/-- Lower the intercept by 1/260000000, keeping all donor constraints. -/
private def strictTop : Box :=
  { rectanglesTop with intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 10000001 260000000)) }

private theorem strictTop_extra : strictTop.extraOK = true := by decide +kernel

private theorem strictTop_steps : ∀ d ∈ List.range' 1 15, strictTop.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

theorem ten_side_top_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (D : TenSideSmallData U S P a s) (hs : s ≤ 7 / 23)
    (ha : 39 / 1000 ≤ a) (hb : a ≤ 1 / 25) :
    29 / 25 * a + P (s - 5 * a) < (4 * s - 1 / 2) / 13 := by
  have hl := D.hl
  have h := T5b.levScore (s := s) strictTop_extra strictTop_steps
    (by norm_num [strictTop, rectanglesTop, NQ.val_ofFrac]) rfl D.hP D.hD
    (by simpa [strictTop, rectanglesTop, NQ.val_ofFrac] using hl)
    (by simpa [strictTop, rectanglesTop, NQ.val_ofFrac] using hs)
    (by simpa [strictTop, rectanglesTop, NQ.val_ofFrac] using ha)
    (by simpa [strictTop, rectanglesTop, NQ.val_ofFrac] using hb)
    (by simp [strictTop, rectanglesTop])
    (by
      norm_num [strictTop, rectanglesTop, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      linarith)
    (fun _ => by
      norm_num [strictTop, rectanglesTop, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      linarith)
  have htop : strictTop.top s a = s - 5 * a := by
    norm_num [strictTop, rectanglesTop, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
    ring
  rw [htop] at h
  norm_num [strictTop, rectanglesTop, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at h
  linarith only [h]

end Erdos361.Reciprocal
