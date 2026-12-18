module

public import Erdos361.Exact.SevenRightData
public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.Row17.SaturatedRows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Small saturated orders on the lower order-seven ramp

Tail classes start at eleven twenty-fourths. Each repeated label
and each pair landing opposite such a class therefore costs at least
thirteen twenty-fourths. A pure hit with enough copies also charges
the early part of the class to the missing zero width.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {e : ℕ} [NeZero e] {s : ℝ} {b : ZMod e} {C : Finset (ZMod e)}

/-- Mass bounds in the quotient after normalizing the target by a unit. -/
structure SevenRightSatRows (s : ℝ) (b : ZMod e) (C : Finset (ZMod e))
    (m : ZMod e → ℝ) : Prop where
  lo : 13 / 36 ≤ s
  hi : s < 2 / 5
  zero : m 0 ≤ s
  total : ∑ i, m i = (e : ℝ) * ((3 * s - 1 / 2) / 7)
  absent : ∀ i, b - i ∈ C → m i = 0
  copies : ∀ i (k : ℕ), 2 ≤ k → b - k • i ∈ C → 13 / 24 ≤ (k : ℝ) * (s - m i)
  pair : ∀ i j, b - (i + j) ∈ C → 0 < m i → 0 < m j → m i + m j ≤ 2 * s - 13 / 24
  double : ∀ i, 2 • i = b → m i ≤ s - m 0 ∧ (0 < m i → 1 / 10 ≤ s - m 0)
  charge : ∀ i (k h : ℕ), 4 * k ≤ 3 * h → 3 ≤ h → b - k • i ∈ C → h • i = b →
    (h : ℝ) * (m i - s) ≤ s - m 0 - 1

/-- The normalized profile satisfies the repeat, pair and pure-hit bounds. -/
theorem seven_right_sat_rows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {μ lam : ZMod e → ℝ} (D : SevenRightData U S P a s)
    (hL : LabelProfile U S s e μ lam) (f : ZMod e ≃+ ZMod e)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = f b) (h0 : 0 ∈ C)
    (htail : ∀ c ∈ C, LabelTail U S e (f c) (11 / 24)) :
    SevenRightSatRows s b C (fun i => μ (f i)) := by
  have hs : 0 ≤ s := by linarith only [D.hl]
  have he := NeZero.pos e
  have hw : μ 0 ≤ s :=
    (labelMass_le_width he D.hP hs hL 0).trans (max_le hs (sub_le_self s D.ha))
  have hcost (i : ZMod e) (k : ℕ) (hc : b - k • i ∈ C) (hi : 0 < μ (f i)) :
      13 / 24 ≤ (k : ℝ) * lam (f i) := by
    have ht := htail _ hc
    rw [map_sub, map_nsmul] at ht
    linarith only [labelLeastRow D.hP hL hb hi (by norm_num) ht]
  refine ⟨D.hl, D.hu, by simpa using hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Equiv.sum_comp f.toEquiv μ).trans ?_
    rw [sum_labelMass D.hP.toIsProfile hL, D.hm]
  · intro i hi
    have h := labelMass_zero_of_complementTail D.hP hs (by linarith only [D.hu])
      (by linarith only [D.hu]) hb hL (htail _ hi)
    simpa using h
  · intro i k hk hc
    by_cases hi : 0 < μ (f i)
    · exact (hcost i k hc hi).trans (mul_le_mul_of_nonneg_left
        (le_sub_iff_add_le.mpr (labelPacking he D.hP hs hL hi).1) (Nat.cast_nonneg _))
    · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith only [mul_le_mul hk' (show 13 / 36 ≤ s - μ (f i) by linarith only [D.hl, hi])
        (by norm_num) (Nat.cast_nonneg _)]
  · intro i j hc hi hj
    have ht := htail _ hc
    rw [map_sub, map_add] at ht
    have h := labelTailRow D.hP hL hs he hb ![f i, f j]
      (by intro t; fin_cases t <;> assumption) (by norm_num : (0 : ℝ) ≤ 11 / 24)
      (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using ht)
    norm_num [Fin.sum_univ_two] at h
    linarith
  · intro i hi
    rw [map_zero]
    by_cases hp : 0 < μ (f i)
    · have hc := hcost i 2 (by rwa [hi, sub_self]) hp
      have hr := Row17.saturated_zero_reflection D.hP hL he hs hb hp
        (show 2 • f i = f b by rw [← map_nsmul, hi])
      have hp' := (labelPacking he D.hP hs hL hp).1
      norm_num at hc hr
      rcases hr with h | h <;> refine ⟨?_, fun _ => ?_⟩ <;> linarith [D.hl, D.hu]
    · exact ⟨(le_of_not_gt hp).trans (sub_nonneg.mpr hw), fun h => (hp h).elim⟩
  · intro i k h hkh hh hc hh'
    rw [map_zero]
    have hh₃ : (3 : ℝ) ≤ h := by exact_mod_cast hh
    have hh₀ : (0 : ℝ) < h := by linarith
    have hhs : 1 / (h : ℝ) ≤ s := by
      rw [div_le_iff₀ hh₀]
      linarith only [mul_le_mul D.hl hh₃ (by norm_num) hs]
    by_cases hp : 0 < μ (f i)
    · have hlam := D.ha.trans (labelPacking he D.hP hs hL hp).2
      have hkh' : 4 * (k : ℝ) ≤ 3 * h := by exact_mod_cast hkh
      have hlate : 1 - (h : ℝ) * lam (f i) - s ≤ 0 := by
        linarith only [mul_le_mul_of_nonneg_right hkh' hlam, hcost i k hc hp, D.hl]
      have hcharge := Row17.saturated_early_charge D.hP hL he hs hb hp
        (show 1 ≤ h by omega) (by rw [← map_nsmul, hh'])
      rw [max_eq_right (sub_nonneg.mpr hhs), max_eq_left hlate] at hcharge
      linarith only [hcharge, mul_one_div_cancel hh₀.ne']
    · have hlow := mul_le_mul_of_nonneg_left hhs hh₀.le
      rw [mul_one_div_cancel hh₀.ne'] at hlow
      linarith only [hlow, hw, mul_nonpos_of_nonneg_of_nonpos hh₀.le (le_of_not_gt hp)]

end Erdos361.Reciprocal
