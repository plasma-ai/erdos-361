module

public import Erdos361.Exact.OuterLowData
public import Erdos361.UpperBound.Outer.LowBands.Packing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaling competitive packing rows down to the join

The ratio of the baseline to the linear bound scales every word inequality
back to the join. A word reaching the target has at least `k + 1` letters.
At that length the scale is exact, and for longer words there is slack.
-/

@[expose] public section

namespace Erdos361.Reciprocal

theorem outer_low_scale {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {k : ℕ} (D : OuterLowData U S P a t k)
    {d : ℕ} [NeZero d] {A : Finset (ZMod d)} {b : ZMod d} {μ : ZMod d → ℝ}
    (hrows : PackingRows d A b t μ) (hsum : ∑ r, μ r = d * P t) :
    ∃ ν : ZMod d → ℝ, PackingRows d A b (bandJoin k) ν ∧
      d * bandBaseline k ≤ ∑ r, ν r ∧ ((t ≠ bandJoin k ∨ μ 0 < t) → ν 0 < bandJoin k) ∧
      (∀ c, ShiftedRows d A b t μ c (2 * t) →
        ShiftedRows d A b (bandJoin k) ν c (2 * bandJoin k)) := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by have := D.hk; omega)
  have hB : 0 < bandBaseline k := by unfold bandBaseline; positivity
  have hJ : bandJoin k - 1 / ((k : ℝ) + 1) = bandBaseline k := by
    unfold bandJoin bandBaseline
    field_simp
    ring
  have hle : bandBaseline k ≤ t - 1 / ((k : ℝ) + 1) := by linarith [D.hl]
  let c := bandBaseline k / (t - 1 / ((k : ℝ) + 1))
  have hc : 0 < c := div_pos hB (hB.trans_le hle)
  have hc1 : c ≤ 1 := (div_le_one (hB.trans_le hle)).mpr hle
  have heq : c * (t - 1 / ((k : ℝ) + 1)) = bandBaseline k :=
    div_mul_cancel₀ _ (hB.trans_le hle).ne'
  have hscale : ((k : ℝ) + 1) * (bandJoin k - c * t) = 1 - c := by
    have h1 : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by field_simp
    linear_combination ((k : ℝ) + 1) * hJ - ((k : ℝ) + 1) * heq + (1 - c) * h1
  have hct : c * t ≤ bandJoin k := by
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hscale.symm ▸ sub_nonneg.mpr hc1)
      (by positivity : (0 : ℝ) < k + 1))
  have hard (l : ℕ) (z : ℝ) (hz : 0 ≤ z) (h : z + 1 ≤ l * t) :
      c * z + 1 ≤ l * bandJoin k := by
    have hlen : k + 1 ≤ l := by
      by_contra! hn
      have hkk : (k : ℝ) * t < 1 := by
        rw [mul_comm]
        exact (lt_div_iff₀ hk).mp D.hu
      have hlt : (l : ℝ) ≤ k := by exact_mod_cast (show l ≤ k by omega)
      have ht : 0 ≤ t := le_trans (by unfold bandJoin; positivity) D.hl
      linarith [mul_le_mul_of_nonneg_right hlt ht]
    have hlen' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hlen
    have hslack := mul_le_mul_of_nonneg_right hlen' (sub_nonneg.mpr hct)
    linarith [mul_le_mul_of_nonneg_left h hc.le]
  let ν : ZMod d → ℝ := fun i => c * μ i
  have hmap (w : List (ZMod d)) : (w.map ν).sum = c * (w.map μ).sum := by
    induction w with
    | nil => simp
    | cons i w ih => simp only [List.map_cons, List.sum_cons, ih, mul_add, ν]
  have hnn (w : List (ZMod d)) : 0 ≤ (w.map μ).sum := by
    induction w with
    | nil => simp
    | cons i w ih => simpa only [List.map_cons, List.sum_cons] using add_nonneg (hrows.nonneg i) ih
  have hdense (i : ZMod d) (hi : bandJoin k < 2 * ν i) : t < 2 * μ i := by
    apply lt_of_mul_lt_mul_left _ hc.le
    unfold ν at hi
    linarith
  refine ⟨ν, ⟨fun i => mul_nonneg hc.le (hrows.nonneg i), ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi
    simp [ν, hrows.zero_of_notMem i hi]
  · intro i
    exact (mul_le_mul_of_nonneg_left (hrows.le i) hc.le).trans hct
  · intro w hw hmiss
    rw [hmap]
    have hlen : 1 ≤ (w.length : ℝ) := by
      have hv : w ≠ [] := by
        intro he
        subst w
        have hh := hrows.closure [] hw hmiss
        simp at hh
        linarith [D.hl, show 0 < 1 / ((k : ℝ) + 1) by positivity]
      exact_mod_cast List.length_pos_iff.mpr hv
    linarith [mul_le_mul_of_nonneg_left (hrows.closure w hw hmiss) hc.le,
      mul_nonneg (sub_nonneg.mpr hlen) (sub_nonneg.mpr hct)]
  · intro h w hw hsum
    rw [hmap]
    have h' := hard (w.length + 2) (2 * μ 0 + (w.map μ).sum)
      (add_nonneg (mul_nonneg (by norm_num) (hrows.nonneg _)) (hnn w))
      (by push_cast; exact hrows.zero (hdense 0 h) w hw hsum)
    push_cast at h'
    unfold ν
    linarith
  · intro i hi m hm w hw hsum
    rw [hmap]
    have h' := hard (m + w.length) (m * μ i + (w.map μ).sum)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hrows.nonneg _)) (hnn w))
      (by push_cast; exact hrows.lev i (hdense i hi) m hm w hw hsum)
    push_cast at h'
    unfold ν
    linarith
  · unfold ν
    rw [← Finset.mul_sum, hsum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (heq.ge.trans (mul_le_mul_of_nonneg_left D.hm' hc.le)) (Nat.cast_nonneg _)
  · rintro (hne | hμ)
    · have hlt : c * t < bandJoin k := by
        refine hct.lt_of_ne fun h => hne ?_
        rw [h, sub_self, mul_zero] at hscale
        have hc' : c = 1 := by linarith
        simpa [hc'] using h
      exact (mul_le_mul_of_nonneg_left (hrows.le 0) hc.le).trans_lt hlt
    · exact (mul_lt_mul_of_pos_left hμ hc).trans_le hct
  · intro i hi w hw hsum
    rw [hmap]
    have h' := hard (w.length + 2) (w.map μ).sum (hnn w) (by
      push_cast
      linarith [hi w hw hsum])
    push_cast at h'
    linarith

end Erdos361.Reciprocal
