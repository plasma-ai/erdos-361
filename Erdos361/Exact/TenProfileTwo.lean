module

public import Erdos361.Exact.TenProfileDefs
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Excluding two windows at the three-band cutoff

Two projection inequalities bound the mass below the last window.
A translated Lev block from that shorter prefix then has step and
parameter with product at most two.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

private theorem ten_lev_two {a p : ℝ} {F : ℝ → Prop} (ha : 3 / 25 ≤ a) (hb : a < 7 / 50)
    (hp : 9 / 110 - a / 2 ≤ p) (h : TenLev a (3 / 10 - a) p F) : False := by
  obtain ⟨d, j, w, _, hd, hj, hw, hpack, _, hlev⟩ := h
  have hp' : 0 < p := by linarith
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h₃ : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 3 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h₃ hp'.le]
  have hd' : d ≤ 2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
  · rw [one_mul] at hdj
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · have h₇ := (hlev 7 (by decide)).1 (by decide) (by decide)
      have h₈ := (hlev 8 (by decide)).1 (by decide) (by decide)
      norm_num at hpack h₇ h₈
      have he := h₇ (by linarith)
      have he' := h₈ (by linarith)
      linarith
    · have h₇ := (hlev 7 (by decide)).1 (by decide) (by decide)
      norm_num at hpack h₇
      have he := h₇ (by linarith)
      linarith
  · have hj' : j = 1 := by omega
    subst j
    have h₅ := (hlev 5 (by decide)).2
    norm_num at hpack h₅
    have he := h₅ (by linarith)
    linarith

/-- Scales of at least one tenth give at most two nonzero windows. -/
theorem ten_profile_two {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hm : P (3 / 10) = 3 / 55) (hproj : TenProjection P a)
    (hlev : ∀ t : ℝ, 0 < P t → TenLev a t (P t) (fun w => P (a + w) = P t))
    (ha : 1 / 10 ≤ a) (hb : a < 7 / 50) : False := by
  have hzero := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
    (3 / 10 - a - a) (by linarith)
  have h₁ := hproj [3 / 10, 3 / 10, 3 / 10 - a]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro z (rfl | rfl | rfl) <;> constructor <;> linarith)
    (by simp only [List.sum_cons, List.sum_nil]; linarith)
  have h₂ := hproj [3 / 10 - a, 3 / 10 - a, 3 / 10 - a, 3 / 10 - a]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, or_self]
        rintro z rfl
        constructor <;> linarith)
    (by simp only [List.sum_cons, List.sum_nil]; linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hm, hzero] at h₁ h₂
  exact ten_lev_two (by linarith) hb (by linarith) (hlev (3 / 10 - a) (by linarith))

end Erdos361.Reciprocal
