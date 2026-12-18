module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 1, range 9: the second-donor cover

Generated certificate data.

The variables are the scale `a` of the least member, the span `v` of the first donor, and
the span `w` and mass `m` of the second donor, of Lev type `(1, 1)`. Every point gets a block
of `h ≥ 2` copies of the second donor, `f` copies of the first donor's top, `j` copies of the
second donor's top and `p` copies of the least member, whose Lev interval straddles `1`. -/

@[expose] public section

namespace Erdos361.Certificates.Row1TwoDonors

/-- **The second-donor cover.** -/
theorem secondDonor_cover {a v w m : ℝ} (ha₁ : 1 / 10 ≤ a) (ha₂ : a ≤ 4 / 35) (hv₁ : 3 / 56 < v)
    (hv₂ : 2 * a + v ≤ 79 / 280) (hv₃ : 7 * a + 3 * v < 4 * (79 / 280 - 1 / 20))
    (hcase : 11 / 30 ≤ v + 3 * a) (hm : 1 / 20 - (a + v) / 4 < m) (hmw : m ≤ w)
    (hw : w ≤ 79 / 280 - 2 * a - v) :
    ∃ h p f j : ℕ, 2 ≤ h ∧
      ((h : ℝ) + p + f + j) * a + (2 + j) * w + f * v - 2 * m < 1 ∧
      1 < ((h : ℝ) + p + f + j) * a + (h - 2 + j) * w + f * v + 2 * m := by
  rcases le_total v (9 / 140 : ℝ) with h | h
  · rcases le_total w (1 / 70 : ℝ) with h | h
    · rcases le_total v (2 / 35 : ℝ) with h | h
      · exact ⟨7, 1, 0, 1, by norm_num, by push_cast; linarith,
          by push_cast; linarith⟩
      · rcases le_total a (29 / 280 : ℝ) with h | h
        · rcases le_total v (17 / 280 : ℝ) with h | h
          · exact ⟨6, 0, 0, 3, by norm_num, by push_cast; linarith,
              by push_cast; linarith⟩
          · rcases le_total w (3 / 280 : ℝ) with h | h
            · rcases le_total v (1 / 16 : ℝ) with h | h
              · exact ⟨3, 5, 1, 0, by norm_num, by push_cast; linarith,
                  by push_cast; linarith⟩
              · rcases le_total a (57 / 560 : ℝ) with h | h
                · exact ⟨3, 4, 1, 1, by norm_num, by push_cast; linarith,
                    by push_cast; linarith⟩
                · rcases le_total w (1 / 112 : ℝ) with h | h
                  · exact ⟨3, 5, 1, 0, by norm_num, by push_cast; linarith,
                      by push_cast; linarith⟩
                  · rcases le_total a (23 / 224 : ℝ) with h | h
                    · exact ⟨3, 5, 1, 0, by norm_num, by push_cast; linarith,
                        by push_cast; linarith⟩
                    · exact ⟨4, 0, 0, 5, by norm_num, by push_cast; linarith,
                        by push_cast; linarith⟩
            · rcases le_total v (1 / 16 : ℝ) with h | h
              · exact ⟨6, 0, 0, 3, by norm_num, by push_cast; linarith,
                  by push_cast; linarith⟩
              · rcases le_total w (1 / 80 : ℝ) with h | h
                · rcases le_total a (57 / 560 : ℝ) with h | h
                  · exact ⟨4, 4, 1, 0, by norm_num, by push_cast; linarith,
                      by push_cast; linarith⟩
                  · exact ⟨5, 0, 0, 4, by norm_num, by push_cast; linarith,
                      by push_cast; linarith⟩
                · exact ⟨4, 0, 2, 2, by norm_num, by push_cast; linarith,
                    by push_cast; linarith⟩
        · exact ⟨4, 0, 2, 2, by norm_num, by push_cast; linarith,
            by push_cast; linarith⟩
    · exact ⟨5, 0, 2, 1, by norm_num, by push_cast; linarith,
        by push_cast; linarith⟩
  · rcases le_total v (1 / 14 : ℝ) with h | h
    · rcases le_total w (3 / 280 : ℝ) with h | h
      · rcases le_total v (19 / 280 : ℝ) with h | h
        · rcases le_total a (29 / 280 : ℝ) with h | h
          · rcases le_total a (57 / 560 : ℝ) with h | h
            · exact ⟨5, 3, 1, 0, by norm_num, by push_cast; linarith,
                by push_cast; linarith⟩
            · rcases le_total v (37 / 560 : ℝ) with h | h
              · rcases le_total w (1 / 112 : ℝ) with h | h
                · rcases le_total a (23 / 224 : ℝ) with h | h
                  · exact ⟨3, 5, 1, 0, by norm_num, by push_cast; linarith,
                      by push_cast; linarith⟩
                  · exact ⟨3, 0, 4, 0, by norm_num, by push_cast; linarith,
                      by push_cast; linarith⟩
                · rcases le_total a (23 / 224 : ℝ) with h | h
                  · exact ⟨3, 5, 1, 0, by norm_num, by push_cast; linarith,
                      by push_cast; linarith⟩
                  · exact ⟨3, 0, 4, 0, by norm_num, by push_cast; linarith,
                      by push_cast; linarith⟩
              · exact ⟨3, 0, 4, 0, by norm_num, by push_cast; linarith,
                  by push_cast; linarith⟩
          · exact ⟨3, 0, 4, 0, by norm_num, by push_cast; linarith,
              by push_cast; linarith⟩
        · rcases le_total w (1 / 140 : ℝ) with h | h
          · rcases le_total a (57 / 560 : ℝ) with h | h
            · exact ⟨3, 0, 4, 0, by norm_num, by push_cast; linarith,
                by push_cast; linarith⟩
            · rcases le_total v (39 / 560 : ℝ) with h | h
              · exact ⟨2, 1, 4, 0, by norm_num, by push_cast; linarith,
                  by push_cast; linarith⟩
              · exact ⟨3, 5, 1, 0, by norm_num, by push_cast; linarith,
                  by push_cast; linarith⟩
          · rcases le_total a (57 / 560 : ℝ) with h | h
            · exact ⟨5, 3, 1, 0, by norm_num, by push_cast; linarith,
                by push_cast; linarith⟩
            · exact ⟨3, 0, 4, 0, by norm_num, by push_cast; linarith,
                by push_cast; linarith⟩
      · rcases le_total v (19 / 280 : ℝ) with h | h
        · rcases le_total w (1 / 70 : ℝ) with h | h
          · rcases le_total a (57 / 560 : ℝ) with h | h
            · exact ⟨4, 4, 1, 0, by norm_num, by push_cast; linarith,
                by push_cast; linarith⟩
            · exact ⟨3, 0, 2, 3, by norm_num, by push_cast; linarith,
                by push_cast; linarith⟩
          · exact ⟨3, 0, 2, 3, by norm_num, by push_cast; linarith,
              by push_cast; linarith⟩
        · exact ⟨4, 4, 1, 0, by norm_num, by push_cast; linarith,
            by push_cast; linarith⟩
    · exact ⟨4, 3, 1, 1, by norm_num, by push_cast; linarith,
        by push_cast; linarith⟩

end Erdos361.Certificates.Row1TwoDonors
