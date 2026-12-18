module

public import Erdos361.Exact.FifthRiseData
import Erdos361.Exact.FifthRiseLev
import Erdos361.Exact.FifthRiseProjection
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Four and five windows on the rise to two fifths

Reversed pairs and projection words force enough mass in the last
prefix to leave only Lev types with product at most four.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a r s : ℝ}

/-- Lower the top until the reversed pairs fit, charging the lost sites. -/
private theorem fifth_rise_mid_reverse (D : FifthRiseData U S P a r s) (k : ℕ) :
    P r - P (r - k * a) ≤ k * a / 4 ∨
    P r - P (r - k * a) ≤ r - 1 / 4 - (k - 1 : ℝ) * a / 4 := by
  let t := min r ((1 + (2 * (k : ℝ) - 1) * a) / 4)
  have ht : t ≤ r := min_le_left _ _
  have ht' : t ≤ (1 + (2 * (k : ℝ) - 1) * a) / 4 := min_le_right _ _
  have h := reverseWindows D.hP.toIsProfile D.ha.le (fifth_rise_pair D) t k
    (by linarith [D.hr, D.ha]) (by linarith)
  rw [sum_windowMass_range] at h
  have hsite := profile_sub_le D.hP.toIsProfile ht
  have hmono := profile_monotone D.hP.toIsProfile (show t - k * a ≤ r - k * a by linarith)
  have he : t = r ∨ t = (1 + (2 * (k : ℝ) - 1) * a) / 4 := min_choice _ _
  rcases he with he | he
  · left
    linarith
  · right
    linarith

/-- With four windows, use the triple and the three copies of the
third window. Two more words give the sharper bound near the top. -/
private theorem fifth_rise_mid_four_rows (D : FifthRiseData U S P a r s)
    (ha : 4 * a ≤ r) (hb : r < 5 * a) :
    r - 3 / 10 ≤ a ∧ r - 3 / 10 - 6 * a / 7 ≤ P (r - 3 * a) ∧
    (6 * (r - 3 / 10) / 5 - a ≤ P (r - 3 * a) ∨
      r - 3 / 10 - 5 * a / 6 - (4 * r - 1 - 6 * a) / 3 ≤ P (r - 3 * a)) := by
  have hl := D.hl
  have hm := D.hm
  have h₀ : r - 3 / 10 ≤ a := by
    have h := fifth_rise_mid_reverse D 4
    push_cast at h
    rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (r - 4 * a)
      (by linarith)] at h
    rcases h with h | h <;> linarith
  have h₁ : 0 ≤ r - a := by linarith
  have h₂ : 0 ≤ r - 2 * a := by linarith
  have h₃ : 0 ≤ r - 3 * a := by linarith
  have hpair := fifth_rise_pair D _ _ h₁ h₂ (by linarith)
  have htriple := fifth_rise_triple D (u := r) (by linarith) h₁ (by linarith [D.hr])
  have hfour := fifth_rise_four D h₂ (by linarith)
  have hsum : windowMass P a r + windowMass P a (r - a) + windowMass P a (r - 2 * a) +
      P (r - 3 * a) = r - 3 / 10 := by
    unfold windowMass
    rw [show r - a - a = r - 2 * a by ring, show r - 2 * a - a = r - 3 * a by ring]
    linarith
  refine ⟨h₀, by linarith, ?_⟩
  have h₁₂₂ := fifth_rise_projection_word D [r - a, r - 2 * a, r - 2 * a] (by simp [h₁, h₂])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h₁₂₂
  rcases le_total (4 * r) (1 + 6 * a) with h | h
  · left
    rw [max_eq_left (by linarith)] at h₁₂₂
    have h₁₁₃ := fifth_rise_word D [r - a, r - a, r - 3 * a] (by simp [h₁, h₃])
      (by simp; linarith)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h₁₁₃
    have hz : windowMass P a (r - 3 * a) = P (r - 3 * a) := by
      rw [windowMass, profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
        (r - 3 * a - a) (by linarith), sub_zero]
    rw [hz] at h₁₁₃
    linarith
  · right
    rw [max_eq_right (by linarith)] at h₁₂₂
    linarith

/-- With five windows the three projection words, together with the
middle pair, bound the first four windows by thirteen twelfths of a. -/
private theorem fifth_rise_mid_five_rows (D : FifthRiseData U S P a r s)
    (ha : 5 * a ≤ r) (hb : r < 6 * a) :
    4 * (r - 3 / 10) ≤ 5 * a ∧ r - 3 / 10 - 13 * a / 12 ≤ P (r - 4 * a) ∧
    (r - 3 / 10 - a ≤ P (r - 4 * a) ∨ 3 * a / 4 - 1 / 20 ≤ P (r - 4 * a)) := by
  have hl := D.hl
  have hm := D.hm
  have h₀ : 4 * (r - 3 / 10) ≤ 5 * a := by
    have h := fifth_rise_mid_reverse D 5
    push_cast at h
    rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (r - 5 * a)
      (by linarith)] at h
    rcases h with h | h <;> linarith
  have h₁ : 0 ≤ r - a := by linarith
  have h₂ : 0 ≤ r - 2 * a := by linarith
  have h₃ : 0 ≤ r - 3 * a := by linarith
  have hpair := fifth_rise_pair D _ _ h₂ h₂ (by linarith)
  have htriple := fifth_rise_triple D h₁ h₁ (by linarith [D.hr])
  have h₁₃₃ := fifth_rise_word D [r - a, r - 3 * a, r - 3 * a] (by simp [h₁, h₃])
    (by simp; linarith)
  have h₂₂₃ := fifth_rise_word D [r - 2 * a, r - 2 * a, r - 3 * a] (by simp [h₂, h₃])
    (by simp; linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h₁₃₃ h₂₂₃
  have hsum : windowMass P a r + windowMass P a (r - a) + windowMass P a (r - 2 * a) +
      windowMass P a (r - 3 * a) + P (r - 4 * a) = r - 3 / 10 := by
    unfold windowMass
    rw [show r - a - a = r - 2 * a by ring, show r - 2 * a - a = r - 3 * a by ring,
      show r - 3 * a - a = r - 4 * a by ring]
    linarith
  refine ⟨h₀, by linarith, ?_⟩
  have h := fifth_rise_mid_reverse D 4
  push_cast at h
  rcases h with h | h
  · left
    linarith
  · right
    linarith

/-- The possible pairs of step and parameter when the span is less
than five times the mass. -/
private theorem fifth_rise_mid_types (D : FifthRiseData U S P a r s)
    {t : ℝ} (ht : a ≤ t) (hw : t - a < 5 * P t) :
    ∃ (d j : ℕ) (b : ℝ), FifthRiseLev U S P a r t b d j ∧
      ((d = 1 ∧ (j = 1 ∨ j = 2)) ∨ (d = 1 ∧ (j = 3 ∨ j = 4)) ∨
        ((d = 2 ∨ d = 3 ∨ d = 4) ∧ j = 1) ∨ (d = 2 ∧ j = 2)) := by
  have hp : 0 < P t := by linarith
  obtain ⟨d, j, b, X⟩ := fifth_rise_lev D (D.ha.le.trans ht) hp (by linarith)
  have hdj : d * j ≤ 4 := by
    by_contra! h
    have hprod : (5 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith only [hw, X.hpack, X.hbt, mul_le_mul_of_nonneg_right hprod hp.le]
  have hd := X.hd
  have hj := X.hj
  have hd' := (Nat.le_mul_of_pos_right d hj).trans hdj
  refine ⟨d, j, b, X, ?_⟩
  interval_cases d <;> omega

/-- The tenth and eleventh intervals exclude step one. The sixth
interval misses the reflected cutoff for every step. -/
private theorem fifth_rise_mid_four (D : FifthRiseData U S P a r s)
    (ha : 4 * a ≤ r) (hb : r < 5 * a) : False := by
  have hl := D.hl
  obtain ⟨ha', hp, hp'⟩ := fifth_rise_mid_four_rows D ha hb
  obtain ⟨d, j, b, X, h⟩ := fifth_rise_mid_types D (t := r - 3 * a) (by linarith) (by linarith)
  have hbt := X.hbt
  have hw := X.hpack
  rcases h with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨hd, rfl⟩ | ⟨rfl, rfl⟩
  · have h₁₀ := (X.hexcl 10 (by omega)).1 (by decide)
    rcases hj with rfl | rfl
    · have h₁₁ := (X.hexcl 11 (by decide)).1 (by decide)
      norm_num at hw h₁₀ h₁₁
      rcases h₁₀ with h | h
      · linarith
      rcases h₁₁ with h' | h'
      · rcases hp' with h'' | h'' <;> linarith
      · linarith
    · norm_num at hw h₁₀
      rcases h₁₀ with h | h
      · linarith
      · rcases hp' with h' | h' <;> linarith
  · have h₁₀ := (X.hexcl 10 (by omega)).1 (by decide)
    rcases hj with rfl | rfl <;> norm_num at hw h₁₀ <;> rcases h₁₀ with h | h <;> linarith
  · have h₆ := (X.hexcl 6 (by decide)).2.1
    rcases hd with rfl | rfl | rfl <;> norm_num at hw h₆ <;>
      rcases h₆ with h | h <;> rcases hp' with h' | h' <;> linarith
  · have h₆ := (X.hexcl 6 (by decide)).2.1
    norm_num at hw h₆
    rcases h₆ with h | h <;> linarith

/-- At five windows use the twelfth and thirteenth intervals for
step one and the eighth reflected interval for the larger steps. -/
private theorem fifth_rise_mid_five (D : FifthRiseData U S P a r s)
    (ha : 5 * a ≤ r) (hb : r < 6 * a) : False := by
  have hl := D.hl
  obtain ⟨ha', hp, hp'⟩ := fifth_rise_mid_five_rows D ha hb
  obtain ⟨d, j, b, X, h⟩ := fifth_rise_mid_types D (t := r - 4 * a) (by linarith) (by linarith)
  have hbt := X.hbt
  have hw := X.hpack
  rcases h with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨hd, rfl⟩ | ⟨rfl, rfl⟩
  · have h₁₃ := (X.hexcl 13 (by omega)).1 (by decide)
    rcases hj with rfl | rfl <;> norm_num at hw h₁₃ <;> rcases h₁₃ with h | h <;> linarith
  · have h₁₂ := (X.hexcl 12 (by omega)).1 (by decide)
    rcases hj with rfl | rfl <;> norm_num at hw h₁₂ <;>
      rcases h₁₂ with h | h <;> rcases hp' with h' | h' <;> linarith
  · have h₈ := (X.hexcl 8 (by decide)).2.1
    rcases hd with rfl | rfl | rfl <;> norm_num at hw h₈ <;> rcases h₈ with h | h <;> linarith
  · have h₈ := (X.hexcl 8 (by decide)).2.1
    norm_num at hw h₈
    rcases h₈ with h | h <;> linarith

/-- The interior cutoff cannot lie four or five periods above zero. -/
theorem fifth_rise_mid (D : FifthRiseData U S P a r s)
    (ha : 4 * a ≤ r) (hb : r < 6 * a) : False := by
  rcases lt_or_ge r (5 * a) with h | h
  · exact fifth_rise_mid_four D ha h
  · exact fifth_rise_mid_five D h hb

end Erdos361.Reciprocal
