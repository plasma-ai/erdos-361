module

public import Erdos361.UpperBound.General.Labels
import all Erdos361.UpperBound.Rows.Row16.FloorRetainedSeven
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strictness for a retained tail of multiples of seven -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At most six repetitions of any nonzero label reach the target.
For a short word the tail alone supplies enough zero mass to obtain
the same bound as for a word of length six. -/
private theorem seven_range_repeat {b r : ZMod 7} {μ lam : ZMod 7 → ℝ}
    (hP : StandingProfile U S P a) (ha : 0 ≤ a) (hl : 8 / 27 ≤ s)
    (hL : LabelProfile U S s 7 μ lam) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = b)
    (ht : LabelTail U S 7 0 (4 / 35)) (hb₀ : b ≠ 0) (hr : r ≠ 0) (hμ : 0 < μ r) :
    μ 0 + 6 * μ r ≤ 7 * s - 1 := by
  have hs : 0 ≤ s := by linarith
  have hreach : ∀ b r : ZMod 7, b ≠ 0 → r ≠ 0 →
      ∃ h : Fin 7, 1 ≤ h.val ∧ h.val • r = b := by decide +kernel
  obtain ⟨h, hh, hhit⟩ := hreach b r hb₀ hr
  have hc : LabelCost U S 7 (b - ∑ _ : Fin h.val, r) 0 := by
    simpa [hhit] using labelCost_zero (l := U) (S := S) 7
  have hdef := labelDeficitRow Shared.sumsetGrowth hP hL hs (by decide)
    hb hh (fun _ => r) (fun _ => hμ) (by norm_num) hc ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_zero, max_eq_left (by linarith : 4 / 35 - s ≤ 0)] at hdef
  rcases le_total ((h.val : ℝ) * s - 1) 0 with hsmall | hlarge
  · rw [max_eq_left hsmall] at hdef
    have hh₁ : (1 : ℝ) ≤ h.val := by exact_mod_cast hh
    have hzero := (le_max_right _ _).trans
      (labelTail_lowerWidth hP.le_atTop hL (by decide) (by norm_num) ht)
    linarith only [hdef, hzero, hl, mul_le_mul_of_nonneg_right hh₁ hμ.le]
  · rw [max_eq_right hlarge] at hdef
    have hu : μ r ≤ s := (labelMass_le_width (by decide) hP hs hL r).trans
      (max_le hs (sub_le_self _ ha))
    have hh₆ : (h.val : ℝ) ≤ 6 := by exact_mod_cast (show h.val ≤ 6 by omega)
    linarith only [hdef, mul_le_mul_of_nonneg_right hh₆ (sub_nonneg.mpr hu)]

/-- A tail at height `4/35` excludes two labels summing to the target.
The four possible pairs of nonzero labels admit either a mixed triple
or a triple of one label. A deficit in the zero class gives strictness. -/
theorem seven_range_retained_seven (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hl : 8 / 27 ≤ s) (hu : s ≤ 19 / 60)
    (h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 < s)
    (ht : LabelTail U S 7 0 (4 / 35)) : P s < (2 * s - 1 / 6) / 7 := by
  classical
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hs : 0 ≤ s := by linarith
  obtain ⟨b, hb⟩ := eventually_targetLabel U 7
  have hb₀ : b ≠ 0 := by
    rintro rfl
    linarith only [one_le_of_labelTail_target hP hb ht]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs 7
  have hzero := h7 μ lam hL
  let M (r : ZMod 7) := μ (b * r)
  let E := Finset.univ.filter fun r : ZMod 7 => r ≠ 0 ∧ 0 < M r
  have hpos {r : ZMod 7} (hr : r ∈ insert 0 E) : 0 < M r := by
    rcases Finset.mem_insert.mp hr with rfl | h
    · have h := (le_max_right _ _).trans
        (labelTail_lowerWidth hP.le_atTop hL (by decide) (by norm_num) ht)
      simp only [M, mul_zero]
      linarith
    · exact (Finset.mem_filter.mp h).2.2
  have hpair : ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, x + y ≠ (1 : ZMod 7) := by
    intro x hx y hy hxy
    have hhit : b * x + b * y = b := by rw [← mul_add, hxy, mul_one]
    have h := labelTailRow hP hL hs (by decide) hb ![b * x, b * y]
      (by intro i; fin_cases i; exact hpos hx; exact hpos hy)
      (by norm_num : (0 : ℝ) ≤ 4 / 35) (by simpa [Fin.sum_univ_two, hhit] using ht)
    norm_num [Fin.sum_univ_two] at h
    have hx' := hpos hx
    have hy' := hpos hy
    dsimp only [M] at hx' hy'
    linarith
  obtain ⟨x, y, hx, hy, hne, hE, hhit⟩ :
      ∃ x y : ZMod 7, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ E ⊆ {x, y} ∧
        (x + y + y = 1 ∨ y + y + y = 1) := by
    rcases Row16.normalized_seven_support E (by simp [E]) hpair with h | h | h | h
    · exact ⟨2, 3, by decide, by decide, by decide, h, by decide⟩
    · exact ⟨2, 5, by decide, by decide, by decide, h, by decide⟩
    · exact ⟨3, 6, by decide, by decide, by decide, by rwa [Finset.pair_comm], by decide⟩
    · exact ⟨6, 5, by decide, by decide, by decide, h, by decide⟩
  have hmass : μ 0 + M x + M y = 7 * P s := by
    have hsum : (∑ i, M i) = ∑ i, μ i := Equiv.sum_comp (Equiv.mulLeft₀ b hb₀) μ
    have hsub : (∑ i ∈ ({0, x, y} : Finset (ZMod 7)), M i) = ∑ i, M i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      rw [Finset.mem_insert, not_or] at hi
      refine le_antisymm (le_of_not_gt fun h => ?_) (labelMass_nonneg hL _)
      exact hi.2 (hE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1, h⟩))
    rw [Finset.sum_insert (by simp [hx.symm, hy.symm]), Finset.sum_pair hne,
      show M 0 = μ 0 by simp [M], hsum, sum_labelMass hP.toIsProfile hL] at hsub
    push_cast at hsub
    linarith
  have hrep {r : ZMod 7} (hr : r ≠ 0) : μ 0 + 6 * M r ≤ 7 * s - 1 := by
    by_cases hp : 0 < M r
    · exact seven_range_repeat hP ha hl hL hb ht hb₀ (mul_ne_zero hb₀ hr) hp
    · linarith
  have hx6 := hrep hx
  have hy6 := hrep hy
  by_cases hx' : 0 < M x
  case neg => linarith
  by_cases hy' : 0 < M y
  case neg => linarith
  have hthree (r : ZMod 7) (hr : 0 < M r) (hhit : r + y + y = 1) :
      μ 0 + M r + M y + M y ≤ s := by
    have hhit' : b * r + b * y + b * y = b := by rw [← mul_add, ← mul_add, hhit, mul_one]
    have hc : LabelCost U S 7 (b - ∑ i, ![b * r, b * y, b * y] i) 0 := by
      simpa [Fin.sum_univ_succ, ← add_assoc, hhit'] using labelCost_zero (l := U) (S := S) 7
    have hdef := labelDeficitRow Shared.sumsetGrowth hP hL hs (by decide) hb (by decide)
      ![b * r, b * y, b * y] (by intro i; fin_cases i; exact hr; exact hy'; exact hy')
      (by norm_num) hc ht
    simpa [M, Fin.sum_univ_succ, ← add_assoc, max_eq_left (by linarith : 4 / 35 - s ≤ 0),
      max_eq_left (by linarith : 3 * s - 1 ≤ 0)] using hdef
  rcases hhit with h | h
  · linarith [hthree x hx' h]
  · linarith [hthree y hy' h]

end Erdos361.Reciprocal
