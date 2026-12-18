module

public import Erdos361.UpperBound.Rows.Row16.R40Envelope
import Mathlib.Tactic.Linarith

/-! # Exact integration of a rank envelope with an additional early cap -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Row16

/-- A second occupancy cap up to the early cutoff splits each rectangle into
two parts. The early cap is intersected with the ordinary cap on the first part. -/
theorem width_le_splitRectangles {α : Type} (V : Finset α) (z : α → ℝ) (cut : ℕ → ℝ)
    (K : ℕ) {D : ℝ} (hD : 0 ≤ D) (hDK : D ≤ cut K)
    (hmono : Monotone cut) (hzero : cut 0 = 0) (hz : ∀ r ∈ V, 0 ≤ z r)
    (cap : ℕ → ℕ) (early : ℕ)
    (hcap : ∀ j < K, (V.filter fun r => z r < cut (j + 1)).card ≤ cap j)
    (hearly : (V.filter fun r => z r < D).card ≤ early) :
    (∑ r ∈ V, max 0 (cut K - z r)) ≤
      (∑ j ∈ Finset.range K, (min (cap j) early : ℕ) *
        (min D (cut (j + 1)) - min D (cut j))) +
      (∑ j ∈ Finset.range K, (cap j : ℝ) *
        (max 0 (cut (j + 1) - D) - max 0 (cut j - D))) := by
  classical
  let lo j := min D (cut j)
  let hi j := max 0 (cut j - D)
  let w r := max 0 (z r - D)
  have hlo : Monotone lo := fun _ _ h => min_le_min_left _ (hmono h)
  have hhi : Monotone hi := fun _ _ h => max_le_max_left _ (sub_le_sub_right (hmono h) _)
  have hlo₀ : lo 0 = 0 := by simp [lo, hzero, min_eq_right hD]
  have hhi₀ : hi 0 = 0 := by simp [hi, hzero, max_eq_left (neg_nonpos.mpr hD)]
  have hcLo (j : ℕ) (hj : j < K) : (V.filter fun r => z r < lo (j + 1)).card ≤ min (cap j) early := by
    apply le_min
    · refine (Finset.card_le_card fun r hr => ?_).trans (hcap j hj)
      obtain ⟨hV, hr⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hV, hr.trans_le (min_le_right _ _)⟩
    · refine (Finset.card_le_card fun r hr => ?_).trans hearly
      obtain ⟨hV, hr⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hV, hr.trans_le (min_le_left _ _)⟩
  have hcHi (j : ℕ) (hj : j < K) : (V.filter fun r => w r < hi (j + 1)).card ≤ cap j := by
    refine (Finset.card_le_card fun r hr => ?_).trans (hcap j hj)
    obtain ⟨hV, hr⟩ := Finset.mem_filter.mp hr
    change max 0 (z r - D) < max 0 (cut (j + 1) - D) at hr
    have hp : 0 < max 0 (cut (j + 1) - D) := (le_max_left _ _).trans_lt hr
    have hpos : 0 < cut (j + 1) - D := by
      by_contra! h
      rw [max_eq_left h] at hp
      exact (lt_irrefl _ hp)
    rw [max_eq_right hpos.le] at hr
    exact Finset.mem_filter.mpr ⟨hV, by linarith only [(le_max_right 0 (z r - D)).trans_lt hr]⟩
  have hL := width_le_cutoffRectangles V z lo K hlo hlo₀ hz (fun j => min (cap j) early) hcLo
  have hR := width_le_cutoffRectangles V w hi K hhi hhi₀ (fun r _ => le_max_left 0 _) cap hcHi
  have hsum : (∑ r ∈ V, max 0 (cut K - z r)) =
      (∑ r ∈ V, max 0 (lo K - z r)) + ∑ r ∈ V, max 0 (hi K - w r) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [lo, hi, w, min_eq_left hDK, max_eq_right (sub_nonneg.mpr hDK)]
    obtain h | h := le_total (z r) D
    · rw [max_eq_left (sub_nonpos.mpr h), sub_zero, max_eq_right (sub_nonneg.mpr (h.trans hDK)),
        max_eq_right (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr hDK)]
      ring
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), zero_add]
      congr 1
      ring
  rw [hsum]
  exact add_le_add hL hR

end Erdos361.Row16
