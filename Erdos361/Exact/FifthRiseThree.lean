module

public import Erdos361.Exact.FifthRiseLevData
import Erdos361.Exact.FifthRiseLev
import Erdos361.Exact.FifthRiseProjection
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The three-window case on the rise to two fifths

Pairing three windows bounds the minimum from below. The innermost
prefix then has span less than four times its mass. The eighth and
fifth translated intervals exclude difference steps two and three.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a r s : ℝ}

private theorem fifth_rise_three_budget (D : FifthRiseData U S P a r s)
    (ha : 3 * a ≤ r) (hb : r < 4 * a) :
    1 / 9 < a ∧ windowMass P a (r - a) ≤ a / 4 ∧
      2 * windowMass P a r + windowMass P a (r - a) ≤ a := by
  have hl := D.hl
  have hr := D.hr
  have hm := D.hm
  have hc := fifth_rise_pair D
  have hzero := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  have ht : 2 * windowMass P a r + windowMass P a (r - a) ≤ a := by
    linarith only [fifth_rise_triple D (u := r) (v := r - a) (by linarith) (by linarith)
      (by linarith)]
  have hrev (u : ℝ) (hu : u ≤ r) (hu' : 4 * u ≤ 1 + 5 * a) : P u ≤ 3 * a / 4 := by
    have h := reverseWindows D.hP.toIsProfile D.ha.le hc u 3 (by linarith)
      (by norm_num; linarith)
    rw [sum_windowMass_range] at h
    norm_num at h
    linarith [hzero (u - 3 * a) (by linarith)]
  have hbudget : 4 * r ≤ 1 + 5 * a := by
    by_contra! h
    let u := (1 + 5 * a) / 4
    have hu : u < r := by dsimp [u]; linarith
    have he : 4 * u = 1 + 5 * a := by dsimp [u]; linarith
    have hsmall : a ≤ 1 / 10 := by
      linarith only [hrev u hu.le he.le, profile_sub_le D.hP.toIsProfile hu.le, he, hm]
    have hw := hc (u - a) (u - a) (by linarith) (by linarith) (by linarith)
    have hword := fifth_rise_word D [r - a, r - 2 * a, r - 2 * a]
      (by simp; constructor <;> linarith) (by simp; linarith)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hword
    unfold windowMass at ht hw hword
    rw [show r - a - a = r - 2 * a by ring,
      hzero (r - 2 * a - a) (by linarith)] at hword
    rw [show r - a - a = r - 2 * a by ring] at ht
    linarith only [hm, he, hl, ht, hw, hword, hsmall,
      profile_sub_le D.hP.toIsProfile (show u - a ≤ r - a by linarith),
      profile_monotone D.hP.toIsProfile (show u - a - a ≤ r - 2 * a by linarith)]
  exact ⟨by linarith [hrev r le_rfl hbudget],
    by linarith [hc (r - a) (r - a) (by linarith) (by linarith) (by linarith)], ht⟩

/-- Only the first three parameters of a step-one donor remain. -/
theorem fifth_rise_three (D : FifthRiseData U S P a r s)
    (ha : 3 * a ≤ r) (hb : r < 4 * a) :
    1 / 9 < a ∧ 0 < P (r - 2 * a) ∧ windowMass P a (r - a) ≤ a / 4 ∧
      2 * windowMass P a r + windowMass P a (r - a) ≤ a ∧
      ∃ (j : ℕ) (b : ℝ), j ≤ 3 ∧ FifthRiseLev U S P a r (r - 2 * a) b 1 j := by
  obtain ⟨ha', hq, ht⟩ := fifth_rise_three_budget D ha hb
  have hl := D.hl
  have hr := D.hr
  have hp : r - 3 / 10 - 5 * a / 8 ≤ P (r - 2 * a) := by
    unfold windowMass at hq ht
    rw [show r - a - a = r - 2 * a by ring] at hq ht
    linarith [D.hm]
  have hp₀ : 0 < P (r - 2 * a) := by linarith
  refine ⟨ha', hp₀, hq, ht, ?_⟩
  obtain ⟨d, j, b, L⟩ := fifth_rise_lev D (by linarith) hp₀ (by linarith)
  have hpack := L.hpack
  have hbt := L.hbt
  have hd := L.hd
  have hj := L.hj
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have hprod : (4 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp₀.le]
  have hd₃ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₃ := (Nat.le_mul_of_pos_left j hd).trans hdj
  suffices d = 1 by exact ⟨j, b, hj₃, this ▸ L⟩
  by_contra h
  have hmul := Nat.mul_le_mul_right j (show 2 ≤ d by omega)
  obtain rfl : j = 1 := by omega
  rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl
  · have h₈ := (L.hexcl 8 (by decide)).1 (by decide)
    norm_num at h₈ hpack
    rcases h₈ with h | h <;> linarith
  · have h₅ := (L.hexcl 5 (by decide)).2.1
    norm_num at h₅ hpack
    rcases h₅ with h | h <;> linarith

end Erdos361.Reciprocal
