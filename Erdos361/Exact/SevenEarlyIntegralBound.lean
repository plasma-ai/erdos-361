module

public import Erdos361.Exact.SevenEarlyRanksDefs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Summation by parts in the order-seven rank integral

Keep the first seven rates, using the seventh for all longer words.
Each fall in rate saves at least the fall times the corresponding
unclipped length. On the two-label interval there is an additional
uniform saving if the smallest rate exceeds two over the order.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The displaced cutoffs increase up to the full window. -/
theorem sevenEarlyCut_mono {s a ell : ℝ} (ha : a ≤ s) (h₀ : 0 ≤ ell) (h₁ : ell ≤ 2 * s) :
    Monotone (sevenEarlyCut s a ell) := by
  let c := sevenEarlyCut s a ell
  have hc₀ : c 0 = 0 := by simp [c, sevenEarlyCut]
  have hc₁ : c 10 = s - a := by norm_num [c, sevenEarlyCut]
  apply monotone_nat_of_le_succ
  intro i
  change c i ≤ c (i + 1)
  by_cases hi : i < 10
  · by_cases h : i = 0
    · subst i
      rw [hc₀]
      exact le_max_left _ _
    by_cases h' : i = 9
    · subst i
      rw [show 9 + 1 = 10 from rfl, hc₁]
      norm_num [c, sevenEarlyCut]
      constructor <;> linarith only [ha, h₁]
    unfold c sevenEarlyCut
    rw [ite_eq_right h, ite_eq_right (by omega : ¬10 ≤ i),
      ite_eq_right (by omega : i + 1 ≠ 0), ite_eq_right (by omega : ¬10 ≤ i + 1)]
    apply max_le_max le_rfl
    apply sub_le_sub_right
    exact div_le_div_of_nonneg_left h₀ (Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr (by omega))
  · simp [c, sevenEarlyCut, show 10 ≤ i by omega, show 10 ≤ i + 1 by omega, show i ≠ 0 by omega]

private theorem split_length {D l m r u v g : ℝ}
    (hlm : l ≤ m) (hr : r ≤ u) (hg : min r v ≤ u - g) :
    min r v * (min D m - min D l) + r * (max 0 (m - D) - max 0 (l - D)) ≤
      u * (m - l) - g * (min D m - min D l) := by
  have h₁ := mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr (min_le_min le_rfl hlm : min D l ≤ min D m))
  have h₂ := mul_le_mul_of_nonneg_right hr
    (sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_right hlm D) : max 0 (l - D) ≤ max 0 (m - D)))
  have hsplit (x : ℝ) : max 0 (x - D) = x - min D x := by
    rcases le_total x D with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), min_eq_right h, sub_self]
    · rw [max_eq_right (sub_nonneg.mpr h), min_eq_left h]
  rw [hsplit m, hsplit l] at h₂ ⊢
  linarith only [h₁, h₂]

/-- A decreasing seven-term bound for the rates gives an affine
bound in the cutoff, minimum scale and tail budget. -/
theorem seven_early_integral_bound {s a ell g : ℝ} {e : ℕ} (b : ℕ → ℝ)
    (hu : s ≤ 8 / 27) (ha : a ≤ s) (h₀ : 0 ≤ ell) (h₁ : ell ≤ 2 * s)
    (hb : ∀ h : ℕ, 1 ≤ h → h ≤ 10 → sevenEarlyRate e h ≤ b (min h 7))
    (hm : ∀ h : ℕ, 1 ≤ h → h ≤ 6 → b (h + 1) ≤ b h)
    (hg₀ : 0 ≤ g) (hg : g = 0 ∨ 2 / (e : ℝ) ≤ b 7 - g) :
    sevenEarlyIntegral s a ell e ≤ b 1 * (s - a) -
      (b 1 - b 2) * (ell / 2 - a) - (b 2 - b 3) * (ell / 3 - a) -
      (b 3 - b 4) * (ell / 4 - a) - (b 4 - b 5) * (ell / 5 - a) -
      (b 5 - b 6) * (ell / 6 - a) - (b 6 - b 7) * (ell / 7 - a) -
      g * (2 * ell - 1 - a) := by
  let c := sevenEarlyCut s a ell
  let D := max 0 (2 * ell - 1 - a)
  have hc₀ : c 0 = 0 := by simp [c, sevenEarlyCut]
  have hc₁ : c 10 = s - a := by norm_num [c, sevenEarlyCut]
  have hD : D ≤ s - a := max_le (by linarith only [ha]) (by linarith only [hu, h₁])
  have hD₀ : 0 ≤ D := le_max_left _ _
  have hc := sevenEarlyCut_mono ha h₀ h₁
  have h₂ := hm 1 (by decide) (by decide)
  have h₃ := hm 2 (by decide) (by decide)
  have h₄ := hm 3 (by decide) (by decide)
  have h₅ := hm 4 (by decide) (by decide)
  have h₆ := hm 5 (by decide) (by decide)
  have h₇ := hm 6 (by decide) (by decide)
  have hmin (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 7) : b 7 ≤ b k := by
    interval_cases k <;> linarith only [h₂, h₃, h₄, h₅, h₆, h₇]
  have hsum : sevenEarlyIntegral s a ell e ≤
      ∑ i ∈ Finset.range 10, (b (min (10 - i) 7) * (c (i + 1) - c i) -
        g * (min D (c (i + 1)) - min D (c i))) := by
    unfold sevenEarlyIntegral
    dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hr := hb (10 - i) (by omega) (by omega)
    refine split_length (hc (Nat.le_succ i)) hr ?_
    rcases hg with rfl | h
    · rw [sub_zero]
      exact (min_le_left _ _).trans hr
    · exact (min_le_right _ _).trans (h.trans (sub_le_sub_right (hmin _ (by omega) (by omega)) _))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub (fun i => min D (c i)), hc₁, hc₀, min_eq_left hD,
    min_eq_right hD₀, sub_zero] at hsum
  norm_num [Finset.sum_range_succ, hc₀, hc₁] at hsum
  have hcut (h : ℕ) (hh : 2 ≤ h) (hh' : h ≤ 7) :
      (b (h - 1) - b h) * (ell / (h : ℝ) - a) ≤ (b (h - 1) - b h) * c (11 - h) := by
    have hmono := hm (h - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at hmono
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hmono)
    unfold c sevenEarlyCut
    rw [ite_eq_right (by omega : 11 - h ≠ 0), ite_eq_right (by omega : ¬10 ≤ 11 - h),
      show 11 - (11 - h) = h by omega]
    exact le_max_right _ _
  have hsave := mul_le_mul_of_nonneg_left (le_max_right 0 (2 * ell - 1 - a)) hg₀
  linarith only [hsum, hsave, hcut 2 (by decide) (by decide), hcut 3 (by decide) (by decide),
    hcut 4 (by decide) (by decide), hcut 5 (by decide) (by decide),
    hcut 6 (by decide) (by decide), hcut 7 (by decide) (by decide)]

end Erdos361.Reciprocal
