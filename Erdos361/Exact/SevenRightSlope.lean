module

public import Erdos361.Certificates.Row17Dense.Cover
import Erdos361.Certificates.Row17Dense.Sound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # The total cost of a sharp dense support -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.Row17Dense

variable {d b : ℕ} {E : Finset ℕ} {s : ℝ} {w : ℕ → ℝ}

/-- After filling the active labels, trade a common fraction of
their costs for the same amount of missing zero-class height. -/
theorem seven_right_sum (hd : 7 ≤ d) (hu : d ≤ 20)
    (hl : 13 / 36 ≤ s) (hs : s ≤ 2 / 5) (hc : Cap d b E)
    (hx : ¬ Exceptional d b E) (hn : ∀ r ∈ E, 0 ≤ w r)
    (hword : ∀ word : List ℕ, (∀ r ∈ word, r ∈ E) →
      word.sum % d = b → 1 ≤ (word.map w).sum)
    (he : ((E.card : ℝ) + 1) * s - ∑ r ∈ E, w r = (d : ℝ) * ((3 * s - 1 / 2) / 7)) :
    ∑ r ∈ E, w r ≤ 1 / 2 := by
  let z := ceiling d
  have hz : 0 < z := by
    have h : (1679 : ℝ) / (1600 * 20) ≤ 1679 / (1600 * (d : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by norm_num))
    unfold z ceiling
    linarith only [h, show (0 : ℝ) ≤ d / 1679 by positivity]
  have hz' : 0 ≤ 1 - z := by linarith only [show z < 1 / 5 from ceiling_lt_fifth hd hu]
  let v (r : ℕ) := (1 - z) * w r
  have hv (word : List ℕ) : (word.map v).sum = (1 - z) * (word.map w).sum := by
    induction word with
    | nil => simp
    | cons i t ih => simp only [List.map_cons, List.sum_cons, ih, v, mul_add]
  have hh := hc hl hs hz.le le_rfl (w := v) (fun r hr => mul_nonneg hz' (hn r hr))
    (fun l hmem hb => by
      rw [hv]
      exact le_mul_of_one_le_right hz' (hword l hmem hb))
  have hh' := hh.resolve_right (fun h => hx h.1)
  unfold v at hh'
  rw [← Finset.mul_sum] at hh'
  apply le_of_mul_le_mul_left _ hz
  linarith only [he, hh']

/-- To the right of the tie, the same support at the left endpoint
has slope at least that of the order-seven bound. -/
theorem seven_right_slope (hd : 7 ≤ d) (hl : 13 / 36 < s)
    (hc : Cap d b E) (hx : ¬ Exceptional d b E) (hn : ∀ r ∈ E, 0 ≤ w r)
    (hword : ∀ word : List ℕ, (∀ r ∈ word, r ∈ E) →
      word.sum % d = b → 1 ≤ (word.map w).sum)
    (hz : 0 ≤ ceiling d)
    (he : ((E.card : ℝ) + 1) * s - ∑ r ∈ E, w r = (d : ℝ) * ((3 * s - 1 / 2) / 7))
    (hsum : ∑ r ∈ E, w r ≤ 1 / 2) : d = 7 := by
  have hh := hc (s := 13 / 36) le_rfl (by norm_num) le_rfl hz hn
    (fun l hmem hb => by simpa using hword l hmem hb)
  have h := hh.resolve_right (fun h => hx h.1)
  have hsl : 3 * (d : ℝ) / 7 ≤ E.card + 1 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hl)
    linarith only [h, he]
  have hd' : (d : ℝ) ≤ 7 := by
    linarith only [he, hsum, mul_le_mul_of_nonneg_right hsl (show 0 ≤ s by linarith)]
  exact le_antisymm (by exact_mod_cast hd') hd

end Erdos361.Reciprocal
