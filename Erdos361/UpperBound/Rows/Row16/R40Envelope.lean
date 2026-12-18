module

public import Erdos361.UpperBound.Rows.Row16.R40Occupancy
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integrating label occupancies by closed right endpoints -/

@[expose] public section

open Filter
open scoped BigOperators

namespace Erdos361.Row16

/-- For nonnegative label minima, the total width is bounded by the sum of
rectangle widths times the corresponding right-endpoint occupancy. The strict
comparison of a minimum with a right endpoint permits equality in the word budget. -/
theorem width_le_cutoffRectangles {α : Type} (V : Finset α) (z : α → ℝ) (cut : ℕ → ℝ) (K : ℕ)
    (hmono : Monotone cut) (hzero : cut 0 = 0) (hz : ∀ r ∈ V, 0 ≤ z r)
    (cap : ℕ → ℕ) (hcap : ∀ j < K, (V.filter fun r => z r < cut (j + 1)).card ≤ cap j) :
    (∑ r ∈ V, max 0 (cut K - z r)) ≤
      ∑ j ∈ Finset.range K, (cap j : ℝ) * (cut (j + 1) - cut j) := by
  classical
  have hTel (r : α) (hr : r ∈ V) : max 0 (cut K - z r) =
      ∑ j ∈ Finset.range K, (max 0 (cut (j+1) - z r) - max 0 (cut j - z r)) := by
    rw [Finset.sum_range_sub (fun i => max 0 (cut i - z r)), hzero, zero_sub,
      max_eq_left (neg_nonpos.mpr (hz r hr)), sub_zero]
  have hrect (j : ℕ) :
      ∑ r ∈ V, (max 0 (cut (j+1) - z r) - max 0 (cut j - z r)) ≤
        ∑ r ∈ V, if z r < cut (j + 1) then cut (j+1) - cut j else 0 := by
    apply Finset.sum_le_sum
    intro r _
    have horder := hmono (show j ≤ j + 1 by omega)
    by_cases hr : z r < cut (j + 1)
    · rw [ite_eq_left hr, max_eq_right (sub_nonneg.mpr hr.le)]
      linarith only [le_max_right 0 (cut j - z r)]
    · rw [ite_eq_right hr, max_eq_left (sub_nonpos.mpr (le_of_not_gt hr)),
        max_eq_left (sub_nonpos.mpr (horder.trans (le_of_not_gt hr))), sub_self]
  calc
    _ = ∑ j ∈ Finset.range K, ∑ r ∈ V,
        (max 0 (cut (j+1) - z r) - max 0 (cut j - z r)) := by
      rw [← Finset.sum_comm]
      exact Finset.sum_congr rfl hTel
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      refine (hrect j).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcap j (Finset.mem_range.mp hj)))
        (sub_nonneg.mpr (hmono (by omega : j ≤ j + 1)))

/-- Physical label packing plus the quotient occupancy bound integrates the
profile up to a mesh endpoint. Each rectangle uses a word arity and its
verified quotient-specific cardinality cap. -/
theorem r40_profile_le_cutoffRectangles {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {e k K : ℕ} {b : ZMod e} {T : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (he : 0 < e) (hs : 0 ≤ s) (hH : 0 ≤ H)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T) (hT : e - k ≤ T.card)
    (htail : ∀ r ∈ T, LabelTail U S e r H)
    (cut : ℕ → ℝ) (hmono : Monotone cut) (hzero : cut 0 = 0) (hcut : s ≤ cut K)
    (word cap : ℕ → ℕ) (hword : ∀ j < K, 0 < word j)
    (hbudget : ∀ j < K, (word j : ℝ) * cut (j + 1) ≤ 1 - H)
    (hcap : ∀ j < K, ∀ f : ℕ, 0 < f → f ∣ e → f ≤ k →
      (∀ᶠ n in U, ¬ (e / f) ∣ n) → f * (1 + (k / f - 1) / word j) ≤ cap j) :
    (e : ℝ) * P s ≤ ∑ j ∈ Finset.range K, (cap j : ℝ) * (cut (j + 1) - cut j) := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  let V := (Finset.univ : Finset (ZMod e)).filter fun r => r = 0 ∨ 0 < μ r
  let z (r : ZMod e) := if r = 0 then 0 else lam r
  have hz (r : ZMod e) (hr : r ∈ V) : 0 ≤ z r := by
    by_cases h₀ : r = 0
    · simp [z, h₀]
    · have hμ := (Finset.mem_filter.mp hr).2.resolve_left h₀
      rw [show z r = lam r from ite_eq_right h₀]
      exact ha.trans (labelPacking he hP hs hL hμ).2
  have hsum : (e : ℝ) * P s ≤ ∑ r ∈ V, max 0 (cut K - z r) := by
    rw [← sum_labelMass hP.toIsProfile hL,
      ← Finset.sum_subset (Finset.subset_univ V) (fun r _ hr => ?_)]
    · apply Finset.sum_le_sum
      intro r hr
      by_cases h₀ : r = 0
      · subst r
        have hle := labelMass_le_width he hP hs hL 0
        have hb₀ := max_le hs (sub_le_self s ha)
        have hz₀ : z 0 = 0 := ite_eq_left rfl
        rw [hz₀, sub_zero]
        exact le_max_of_le_right ((hle.trans hb₀).trans hcut)
      · have hμ := (Finset.mem_filter.mp hr).2.resolve_left h₀
        rw [show z r = lam r from ite_eq_right h₀]
        exact le_max_of_le_right (by linarith only [(labelPacking he hP hs hL hμ).1, hcut])
    · have hn : ¬ 0 < μ r := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
      exact le_antisymm (le_of_not_gt hn) (labelMass_nonneg hL r)
  refine hsum.trans (width_le_cutoffRectangles V z cut K hmono hzero hz cap ?_)
  intro j hj
  let E := V.filter fun r => z r < cut (j + 1)
  by_cases htop : 0 < cut (j + 1)
  · have hE₀ : 0 ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, by simpa [z] using htop⟩
    have hcost : ∀ r ∈ E, ∃ c < cut (j + 1), LabelCost U S e r c := by
      intro r hr
      obtain ⟨hrV, hrlt⟩ := Finset.mem_filter.mp hr
      by_cases hr₀ : r = 0
      · subst r
        exact ⟨0, htop, labelCost_zero e⟩
      · have hμ := (Finset.mem_filter.mp hrV).2.resolve_left hr₀
        exact ⟨lam r, by simpa only [z, ite_eq_right hr₀] using hrlt,
          labelCost_of_leastScale hP.le_atTop hL hμ⟩
    obtain ⟨f, hf, hfe, hfk, hno, hE⟩ := r40_rank_occupancy hP he (hword j hj) hH
      (hbudget j hj) hb hT₀ hE₀ hT htail hcost
    exact hE.trans (hcap j hj f hf hfe hfk hno)
  · have hE : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr =>
      (not_lt_of_ge ((le_of_not_gt htop).trans (hz r (Finset.mem_filter.mp hr).1)))
        (Finset.mem_filter.mp hr).2
    change E.card ≤ cap j
    rw [hE, Finset.card_empty]
    exact Nat.zero_le _

end Erdos361.Row16
