module

public import Erdos361.Exact.TenSideHighData
import Erdos361.Exact.TenSideHighTenth
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The three-window range at the upper end of the order-ten plateau -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Compatible sums of eight to twelve terms leave two possibilities
for the first prefix. At the bottom scale the elevenfold upper endpoint
can equal the target, so the twelvefold interval is also needed. -/
private theorem ten_side_high_three_arithmetic {d j : ℕ} {a p w : ℝ}
    (ha : 4 / 55 ≤ a) (hb : a ≤ 1 / 10) (hp : 3 / 55 - a / 2 ≤ p)
    (hd : 0 < d) (hj : 0 < j) (hw : w ≤ 67 / 220 - 3 * a)
    (hpack : (d : ℝ) * j * p ≤ w) (hwidth : w ≤ (d : ℝ) * (j + 1) * p)
    (hfill : ∀ k : ℕ, 2 * j ≤ k → d ∣ k → d ∣ 4620 →
      (k : ℝ) * a + 2 * (j : ℝ) * w - (j : ℝ) * (j + 1) * d * p < 1 →
      (k : ℝ) * a + (k - 2 * (j : ℝ)) * w + (j : ℝ) * (j + 1) * d * p ≤ 1) :
    a = 1 / 10 ∧ p = 1 / 220 ∨ a = 1 / 11 ∧ p = 1 / 110 ∧ a + w = 1 / 10 := by
  have hdj : d * j ≤ 4 := by
    by_contra! h
    have h₅ : (5 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h₅ (show 0 ≤ p by linarith)]
  have hd₄ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₄ := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j <;> try omega
  · have h₁₀ := hfill 10 (by decide) (by decide) (by decide)
    have h₁₁ := hfill 11 (by decide) (by decide) (by decide)
    have h₁₂ := hfill 12 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₁₀ h₁₁ h₁₂
    rcases le_or_gt 1 (10 * a + 2 * w - 2 * p) with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    specialize h₁₀ h
    have hlo : 1 ≤ 11 * a + 2 * w - 2 * p := by
      by_contra! h
      specialize h₁₁ h
      linarith [h₁₂ (by linarith)]
    exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  · have h₁₀ := hfill 10 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₉ := hfill 9 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]
  · have h₉ := hfill 9 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]
  · have h₁₀ := hfill 10 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₁₀ := hfill 10 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₉ := hfill 9 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]
  · have h₈ := hfill 8 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₈
    linarith [h₈ (by linarith)]

/-- After ruling out scale one tenth, the first band is full. -/
theorem ten_side_high_three {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (D : TenSideHighData U S P a) (ha : 4 / 55 ≤ a) (hb : a ≤ 1 / 10)
    (hp : 3 / 55 - a / 2 ≤ P (67 / 220 - 2 * a)) :
    P (1 / 10) - P (1 / 11) = 1 / 110 := by
  obtain ⟨E, hwidth⟩ := A10.exists_prefixDonor_with_span D.hP
    (by linarith : 0 ≤ 67 / 220 - 2 * a) (by linarith)
  have h := ten_side_high_three_arithmetic ha hb hp E.d_pos E.k_pos
    (by linarith [E.b_le] : E.b - a ≤ 67 / 220 - 3 * a) E.span hwidth
    (fun _ hk hd he hl => le_of_not_gt fun hu => E.no_straddle_of_dvd D.hP hk hd
      (D.hS.mono fun _ hn => he.trans hn.1) ⟨hl, hu⟩)
  rcases h with ⟨ha', hp'⟩ | ⟨ha', hp', htop⟩
  · exact (ten_side_high_tenth D ha' hp').elim
  have hzero := Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    (1 / 11) ha'.ge
  have he : E.b = 1 / 10 := by linarith
  rw [← he, ← E.mass_eq, hp', hzero, sub_zero]

end Erdos361.Reciprocal
