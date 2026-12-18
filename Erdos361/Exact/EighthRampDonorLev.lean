module

public import Erdos361.Exact.EighthRampData
import Erdos361.UpperBound.Rows.T3.Gaps
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Short donors on the ramp above three eighths

Away from the unit wedge, eight sums of the donor cover the
target in every matching residue, except at the left endpoint.
There the fivefold reflection excludes the anchor excess.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A unit donor with index two or three uses the sevenfold test
as well, since its eightfold lower endpoint can reach one. -/
private theorem eighth_donor_left {s a p w : ℝ} {d j : ℕ}
    (hs₂ : s ≤ 27 / 70) (ha : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a)
    (hp : (4 * s - 3 / 5) / 11 - 5 * a / 8 ≤ p) (hp₀ : 0 < p)
    (hw : w ≤ s - 3 * a) (hd : 1 ≤ d) (hj : 1 ≤ j) (hdj : d * j ≤ 3)
    (hgate : 13 * a / 4 < 1 - 2 * s + 2 * ((4 * s - 3 / 5) / 11))
    (hseven : d = 1 → 1 ≤ 7 * a + 2 * j * w - j * (j + 1) * d * p ∨
      7 * a + (7 - 2 * (j : ℝ)) * w + j * (j + 1) * d * p ≤ 1) :
    8 * a + 2 * j * w - j * (j + 1) * d * p < 1 := by
  have hd₃ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₃ := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d
  · specialize hseven rfl
    interval_cases j <;> norm_num at hseven ⊢
    · linarith
    · rcases hseven with h | h <;> linarith
    · rcases hseven with h | h <;> linarith
  · obtain rfl : j = 1 := by omega
    norm_num
    linarith
  · obtain rfl : j = 1 := by omega
    norm_num
    linarith

/-- The eightfold upper endpoint can fail only for a full first
band from one ninth to one eighth. -/
private theorem eighth_donor_right {s a p w : ℝ} {d j : ℕ}
    (hs : 91 / 240 ≤ s) (ha : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a)
    (hp : (4 * s - 3 / 5) / 11 - 5 * a / 8 ≤ p) (hp₀ : 0 < p)
    (hw : (d : ℝ) * j * p ≤ w) (hd : 1 ≤ d) (hj : 1 ≤ j) (hdj : d * j ≤ 3)
    (hr : 8 * a + (8 - 2 * (j : ℝ)) * w + j * (j + 1) * d * p ≤ 1) :
    d = 1 ∧ j = 1 ∧ s = 91 / 240 ∧ a = 1 / 9 ∧ p = 1 / 72 ∧ w = 1 / 72 := by
  have hd₃ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₃ := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j <;> norm_num at *
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  all_goals linarith

/-- Outside the unit wedge the only remaining donor has step three
and a nonzero residue. Its filled blocks supply the receiver bounds. -/
theorem eighth_ramp_donor_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthRampData U S P a s) (hT : 1 / 12 < P (23 / 60))
    (ha₁ : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a) (ha₂ : a ≤ s / 3)
    (hapack : 19 * a ≤ 8 * (s - (4 * s - 3 / 5) / 11))
    (hp : (4 * s - 3 / 5) / 11 - 5 * a / 8 ≤ P (s - 2 * a))
    (hgate : 13 * a / 4 < 1 - 2 * s + 2 * ((4 * s - 3 / 5) / 11)) :
    ∃ (ρ : ZMod 3) (w : ℝ), ρ ≠ 0 ∧ 3 * P (s - 2 * a) ≤ w ∧
      w ≤ 6 * P (s - 2 * a) ∧ w ≤ s - 3 * a ∧
      ∀ k : ℕ, 2 ≤ k → ∀ lo hi : ℝ,
        (k : ℝ) * a + 2 * w - 6 * P (s - 2 * a) < lo →
        hi < (k : ℝ) * a + ((k : ℝ) - 2) * w + 6 * P (s - 2 * a) →
        ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 3) = k * ρ → lo * n ≤ z →
          (z : ℝ) ≤ hi * n → z ∈ S n := by
  have hs₁ := D.hl
  have hs₂ := D.hu
  have hp₀ : 0 < P (s - 2 * a) := by linarith only [hs₁, hapack, hp]
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hbc, _, hw₁, hw₂, _, _, hfill⟩ :=
    T3.prefixLevBlock D.hP (c := s - 2 * a) (by linarith only [hs₁, ha₂]) hp₀
  have hw₃ : b - a ≤ s - 3 * a := by linarith
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h₄ : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h₄ hp₀.le]
  have hd₃ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₃ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hmiss (k : ℕ) (hk : 2 * j ≤ k) (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ) :
      1 ≤ k * a + 2 * j * (b - a) - j * (j + 1) * d * P (s - 2 * a) ∨
      k * a + (k - 2 * (j : ℝ)) * (b - a) + j * (j + 1) * d * P (s - 2 * a) ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn, hr, ho⟩ := ((hfill k hk 1 1 h.1 h.2).and (hres.and D.hP.omits)).exists
    exact ho (hn n hr (by simp) (by simp))
  have hl := eighth_donor_left hs₂ ha₁ hp hp₀ hw₃ hd hj hdj hgate (by
    rintro rfl
    simpa using hmiss 7 (by omega) (Eventually.of_forall fun _ => Subsingleton.elim _ _))
  have hmatch (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = 8 * ρ) : False := by
    have hm := hmiss 8 (by omega) (by simpa using hres)
    norm_num at hm
    obtain ⟨rfl, rfl, hs, ha, hmass, hw⟩ :=
      eighth_donor_right hs₁ ha₁ hp hp₀ hw₁ hd hj hdj (hm.resolve_left hl.not_ge)
    have hgap := T3.gap_of_fill D.hP (h := 1) (by norm_num; linarith)
      (hfill 5 (by decide)) (Eventually.of_forall fun _ _ => Subsingleton.elim _ _)
    have heq : P (23 / 60) = P s := by
      apply T3.profile_eq_of_gap D.hP (by linarith) (by linarith)
      intro lo hi hlo hhi
      apply hgap lo hi <;> norm_num <;> linarith
    linarith [D.hm]
  interval_cases d
  · exact (hmatch (Eventually.of_forall fun _ => Subsingleton.elim _ _)).elim
  · have hρ (r : ZMod 2) : (8 : ZMod 2) * r = 0 := by revert r; decide +kernel
    apply False.elim
    apply hmatch
    exact D.hD.mono fun n hn => by
      rw [hρ]
      exact (ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 420).trans hn)
  · have hρ : ρ ≠ 0 := by
      rintro rfl
      apply hmatch
      exact D.hD.mono fun n hn => by
        rw [mul_zero]
        exact (ZMod.natCast_eq_zero_iff n 3).mpr ((by decide : 3 ∣ 420).trans hn)
    obtain rfl : j = 1 := by omega
    norm_num at hw₁ hw₂
    refine ⟨ρ, b - a, hρ, hw₁, by linarith only [hw₂], hw₃, ?_⟩
    intro k hk lo hi hlo hhi
    exact hfill k hk lo hi (by norm_num; linarith only [hlo]) (by norm_num; linarith only [hhi])

end Erdos361.Reciprocal
