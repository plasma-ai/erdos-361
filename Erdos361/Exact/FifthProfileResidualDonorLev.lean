module

public import Erdos361.Exact.FifthProfileData
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOneRows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# Short prefixes at four twenty-firsts

Sums of the short prefix reach the omitted target except in one
unit-step region. There, four reflected intervals leave too little
room between the short prefix and the join.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The three-window range is covered by sixteen summands.
In the two-window range only the unit step at larger scales survives. -/
private theorem fifth_donor_arithmetic {d j : ℕ} {a p w t : ℝ}
    (ha : 5 / 84 ≤ a ∧ a ≤ 1 / 16 ∧ (5 * (1 / 42 - 6 / 43 * a) - a) / 4 ≤ p ∧
        t = 4 / 21 - 2 * a ∨
      5 / 63 ≤ a ∧ a ≤ 2 / 21 ∧ (5 * (1 / 42) - a) / 4 ≤ p ∧ t = 4 / 21 - a)
    (hd : 1 ≤ d) (hj : 1 ≤ j) (hw : w ≤ t - a) (hpack : (d : ℝ) * j * p ≤ w)
    (hfill : ∀ k : ℕ, 2 * j ≤ k → d ∣ k → d ∣ 420 →
      (k : ℝ) * a + 2 * (j : ℝ) * w - (j : ℝ) * (j + 1) * d * p < 1 →
      (k : ℝ) * a + (k - 2 * (j : ℝ)) * w + (j : ℝ) * (j + 1) * d * p ≤ 1) :
    d = 1 ∧ j = 1 ∧ 11 / 126 ≤ a ∧ (5 * (1 / 42) - a) / 4 ≤ p ∧ t = 4 / 21 - a := by
  rcases ha with ⟨ha, hb, hp, ht⟩ | ⟨ha, hb, hp, ht⟩
  · have hdj : d * j ≤ 2 := by
      by_contra! h
      have h₃ : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ p by linarith)]
    have hd₂ := (Nat.le_mul_of_pos_right d hj).trans hdj
    have hj₂ := (Nat.le_mul_of_pos_left j hd).trans hdj
    interval_cases d <;> interval_cases j <;> try omega
    all_goals
      have h₁₆ := hfill 16 (by decide) (by decide) (by decide)
      norm_num at hpack h₁₆
      linarith [h₁₆ (by linarith)]
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h₄ : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ p by linarith)]
  have hd₃ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₃ := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j <;> try omega
  · refine ⟨rfl, rfl, ?_, hp, ht⟩
    by_contra! hl
    have h₁₁ := hfill 11 (by decide) (by decide) (by decide)
    have h₁₂ := hfill 12 (by decide) (by decide) (by decide)
    norm_num at hpack h₁₁ h₁₂
    specialize h₁₁ (by linarith)
    linarith [h₁₂ (by linarith)]
  · have h₁₁ := hfill 11 (by decide) (by decide) (by decide)
    norm_num at hpack h₁₁
    linarith [h₁₁ (by linarith)]
  · have h₁₁ := hfill 11 (by decide) (by decide) (by decide)
    norm_num at hpack h₁₁
    linarith [h₁₁ (by linarith)]
  · have h₁₀ := hfill 10 (by decide) (by decide) (by decide)
    have h₁₂ := hfill 12 (by decide) (by decide) (by decide)
    norm_num at hpack h₁₀ h₁₂
    specialize h₁₀ (by linarith)
    linarith [h₁₂ (by linarith)]
  · have h₁₂ := hfill 12 (by decide) (by decide) (by decide)
    norm_num at hpack h₁₂
    linarith [h₁₂ (by linarith)]

set_option maxHeartbeats 500000 in
/-- The two middle gaps overlap their successors. The first two
distances can have either sign, so charge only their positive parts. -/
private theorem fifth_donor_gaps {a p w : ℝ} (ha : 11 / 126 ≤ a)
    (hp : (5 * (1 / 42) - a) / 4 ≤ p) (hl : p ≤ w) (hu : w ≤ 4 / 21 - 2 * a) :
    p + max 0 ((1 - 5 * a - 3 * w - 2 * p) / 5 - (4 / 21 - a)) +
      max 0 ((1 - 8 * a - 6 * w - 2 * p) / 2 - (1 - 5 * a - 2 * w + 2 * p) / 5) +
      max 0 (1 - 9 * a - 7 * w - 2 * p - (1 - 8 * a - 2 * w + 2 * p) / 2) +
      max 0 ((1 - 5 * a - 3 * w - 2 * p) / 3 - (1 - 9 * a - 2 * w + 2 * p)) +
      max 0 (4 / 21 - (1 - 5 * a - 2 * w + 2 * p) / 3) < 1 / 42 := by
  rw [max_eq_left (by linarith :
      1 - 9 * a - 7 * w - 2 * p - (1 - 8 * a - 2 * w + 2 * p) / 2 ≤ 0),
    max_eq_left (by linarith :
      (1 - 5 * a - 3 * w - 2 * p) / 3 - (1 - 9 * a - 2 * w + 2 * p) ≤ 0),
    max_eq_right (by linarith : 0 ≤ 4 / 21 - (1 - 5 * a - 2 * w + 2 * p) / 3)]
  simp only [max_def]
  split_ifs <;> linarith

set_option maxHeartbeats 600000 in
/-- The forced mass in either short prefix rules out equality at the join. -/
theorem fifth_profile_residual_donor_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : FifthProfileData U S P a s)
    (ha : 5 / 84 ≤ a ∧ a ≤ 1 / 16 ∧
        (5 * (1 / 42 - 6 / 43 * a) - a) / 4 ≤ P (4 / 21 - 2 * a) ∨
      5 / 63 ≤ a ∧ a ≤ 2 / 21 ∧ (5 * (1 / 42) - a) / 4 ≤ P (4 / 21 - a)) : False := by
  obtain ⟨t, ht, hp, hc⟩ : ∃ t : ℝ, 0 ≤ t ∧ 0 < P t ∧
      (5 / 84 ≤ a ∧ a ≤ 1 / 16 ∧ (5 * (1 / 42 - 6 / 43 * a) - a) / 4 ≤ P t ∧
          t = 4 / 21 - 2 * a ∨
        5 / 63 ≤ a ∧ a ≤ 2 / 21 ∧ (5 * (1 / 42) - a) / 4 ≤ P t ∧ t = 4 / 21 - a) := by
    rcases ha with ⟨ha, hb, hp⟩ | ⟨ha, hb, hp⟩
    · exact ⟨4 / 21 - 2 * a, by linarith, by linarith, Or.inl ⟨ha, hb, hp, rfl⟩⟩
    · exact ⟨4 / 21 - a, by linarith, by linarith, Or.inr ⟨ha, hb, hp, rfl⟩⟩
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hbt, _, hpack, _, _, _, hfill⟩ :=
    T3.prefixLevBlock D.hP ht hp
  obtain ⟨rfl, rfl, hlo, hlow, he⟩ := fifth_donor_arithmetic hc hd hj
    (by linarith : b - a ≤ t - a) hpack (by
      intro k hk hd₁ hd₂ hL
      by_contra! hR
      obtain ⟨n, hn, hdiv, ho⟩ := ((hfill k hk 1 1 hL hR).and (D.hd.and D.hP.omits)).exists
      apply ho
      refine hn n ?_ (by simp) (by simp)
      rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd₂.trans hdiv),
        (ZMod.natCast_eq_zero_iff k d).mpr hd₁, zero_mul])
  subst t
  norm_num at hpack
  let w := b - a
  let p := P (4 / 21 - a)
  have h₁ : p ≤ w := hpack
  have h₂ : w ≤ 4 / 21 - 2 * a := by unfold w; linarith
  have hgap (h k : ℕ) (hh : 2 ≤ h) (hk : 0 < k) (l r : ℝ)
      (hl : 1 - h * a - (h - 2 : ℝ) * w - 2 * p ≤ k * l)
      (hr : k * r ≤ 1 - h * a - 2 * w + 2 * p) : P r ≤ P l := by
    have hf := hfill h hh
    have hunit := fun L R hL hR => (hf L R hL hR).mono fun _ hn z => hn z (Subsingleton.elim _ _)
    have h₀ : 0 < a := by linarith
    have h₃ : 0 ≤ (h : ℝ) * a := mul_nonneg (Nat.cast_nonneg h) h₀.le
    unfold w p at hl hr
    exact Row4.profile_le_of_unitBlock D.hP hunit hk
      (by norm_num; linarith) (by norm_num; linarith) (by linarith)
  have g₁ := hgap 5 5 (by decide) (by decide)
    ((1 - 5 * a - 3 * w - 2 * p) / 5) ((1 - 5 * a - 2 * w + 2 * p) / 5)
    (by norm_num; linarith) (by norm_num; linarith)
  have g₂ := hgap 8 2 (by decide) (by decide)
    ((1 - 8 * a - 6 * w - 2 * p) / 2) ((1 - 8 * a - 2 * w + 2 * p) / 2)
    (by norm_num; linarith) (by norm_num; linarith)
  have g₃ := hgap 9 1 (by decide) (by decide)
    (1 - 9 * a - 7 * w - 2 * p) (1 - 9 * a - 2 * w + 2 * p)
    (by norm_num) (by norm_num)
  have g₄ := hgap 5 3 (by decide) (by decide)
    ((1 - 5 * a - 3 * w - 2 * p) / 3) ((1 - 5 * a - 2 * w + 2 * p) / 3)
    (by norm_num; linarith) (by norm_num; linarith)
  have hsub := profile_sub_le_max D.hP.toIsProfile
  have hbound := fifth_donor_gaps hlo hlow h₁ h₂
  linarith only [D.hj, hbound, g₁, g₂, g₃, g₄, show p = P (4 / 21 - a) from rfl,
    hsub (4 / 21 - a) ((1 - 5 * a - 3 * w - 2 * p) / 5),
    hsub ((1 - 5 * a - 2 * w + 2 * p) / 5) ((1 - 8 * a - 6 * w - 2 * p) / 2),
    hsub ((1 - 8 * a - 2 * w + 2 * p) / 2) (1 - 9 * a - 7 * w - 2 * p),
    hsub (1 - 9 * a - 2 * w + 2 * p) ((1 - 5 * a - 3 * w - 2 * p) / 3),
    hsub ((1 - 5 * a - 2 * w + 2 * p) / 3) (4 / 21)]

end Erdos361.Reciprocal
