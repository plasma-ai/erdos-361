module

public import Erdos361.Exact.SevenEarlyIntegralBound
import Erdos361.UpperBound.Rows.Row16.G15RankIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Integrating occupied labels on the order-seven ramp -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The word-length caps control the width above the minimum scale.
Below the doubled tail threshold the additional two-label cap applies. -/
theorem seven_early_rank_width {e : ℕ} {s a ell m : ℝ} (he : 0 < e) (ha₀ : 0 ≤ a)
    (ha : a ≤ s) (hs : s ≤ 8 / 27) (hl : s ≤ ell) (hu : ell ≤ 2 * s)
    (V : Finset (ZMod e)) (z : ZMod e → ℝ)
    (hz : ∀ r ∈ V, a ≤ z r) (hmass : (e : ℝ) * m ≤ ∑ r ∈ V, max 0 (s - z r))
    (hearly : (V.filter fun r => z r < 2 * ell - 1).card ≤ 2)
    (hcap : ∀ (h : ℕ) (t : ℝ), 0 < h → a < t → (h : ℝ) * t ≤ ell →
      ((V.filter fun r => z r < t).card : ℝ) ≤ e * sevenEarlyRate e h) :
    m ≤ sevenEarlyIntegral s a ell e := by
  classical
  let cut := sevenEarlyCut s a ell
  let D := max 0 (2 * ell - 1 - a)
  let cap (i : ℕ) := (V.filter fun r => z r - a < cut (i + 1)).card
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hmono : Monotone cut := sevenEarlyCut_mono ha (ha₀.trans (ha.trans hl)) hu
  have hzero : cut 0 = 0 := by simp [cut, sevenEarlyCut]
  have hlast : cut 10 = s - a := by norm_num [cut, sevenEarlyCut]
  have hD : 0 ≤ D := le_max_left _ _
  have hDK : D ≤ cut 10 := by
    rw [hlast]
    exact max_le (sub_nonneg.mpr ha) (by linarith only [hu, hs])
  have hE : (V.filter fun r => z r - a < D).card ≤ 2 := by
    refine (Finset.card_le_card fun r hr => ?_).trans hearly
    obtain ⟨hrV, hr⟩ := Finset.mem_filter.mp hr
    have h := (lt_max_iff.mp hr).resolve_left (not_lt_of_ge (sub_nonneg.mpr (hz r hrV)))
    exact Finset.mem_filter.mpr ⟨hrV, (sub_lt_sub_iff_right a).mp h⟩
  have hocc (i : ℕ) (hi : i < 10) : (cap i : ℝ) ≤ e * sevenEarlyRate e (10 - i) := by
    have hh : 0 < 10 - i := by omega
    have hcut : ∃ t : ℝ, cut (i + 1) = max 0 (t - a) ∧ ((10 - i : ℕ) : ℝ) * t ≤ ell := by
      by_cases hi' : i = 9
      · subst i
        exact ⟨s, hlast.trans (max_eq_right (sub_nonneg.mpr ha)).symm,
          by norm_num; exact hl⟩
      refine ⟨ell / ((10 - i : ℕ) : ℝ), ?_, (mul_div_cancel₀ _ (Nat.cast_pos.mpr hh).ne').le⟩
      unfold cut sevenEarlyCut
      rw [ite_eq_right (by omega : i + 1 ≠ 0), ite_eq_right (by omega : ¬ 10 ≤ i + 1),
        show 11 - (i + 1) = 10 - i by omega]
    obtain ⟨t, ht, hbudget⟩ := hcut
    rcases lt_or_ge a t with hat | hat
    · simpa only [cap, ht, max_eq_right (sub_nonneg.mpr hat.le), sub_lt_sub_iff_right] using
        hcap (10 - i) t hh hat hbudget
    · have hempty : (V.filter fun r => z r - a < cut (i + 1)) = ∅ := by
        rw [ht, max_eq_left (sub_nonpos.mpr hat)]
        refine Finset.eq_empty_iff_forall_notMem.mpr fun r hr => ?_
        obtain ⟨hrV, hr⟩ := Finset.mem_filter.mp hr
        exact (not_lt_of_ge (sub_nonneg.mpr (hz r hrV))) hr
      unfold cap
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg heR.le (sevenEarlyRate_nonneg _ _)
  have h := Row16.width_le_splitRectangles V (fun r => z r - a) cut 10 hD hDK
    hmono hzero (fun r hr => sub_nonneg.mpr (hz r hr)) cap 2 (fun _ _ => le_rfl) hE
  have hmass' : (e : ℝ) * m ≤ ∑ r ∈ V, max 0 (cut 10 - (z r - a)) := by
    simpa only [hlast, sub_sub_sub_cancel_right] using hmass
  apply (mul_le_mul_iff_of_pos_left heR).mp
  refine (hmass'.trans h).trans ?_
  unfold sevenEarlyIntegral
  dsimp only
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  apply add_le_add
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_assoc, mul_min_of_nonneg _ _ heR.le, mul_div_cancel₀ _ heR.ne']
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr
      (min_le_min_left _ (hmono (Nat.le_succ i))))
    exact le_min ((Nat.cast_le.mpr (min_le_left _ _)).trans (hocc i (Finset.mem_range.mp hi)))
      (Nat.cast_le.mpr (min_le_right _ _))
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hocc i (Finset.mem_range.mp hi)) (sub_nonneg.mpr
      (max_le_max_left _ (sub_le_sub_right (hmono (Nat.le_succ i)) _)))

end Erdos361.Reciprocal
