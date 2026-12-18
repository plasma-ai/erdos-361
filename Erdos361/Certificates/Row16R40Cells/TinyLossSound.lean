module

public import Erdos361.Certificates.Row16R40Cells.TinyChecker
public import Erdos361.UpperBound.Rows.Row16.R40TinyRates
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Semantics of the exact arithmetic for the tiny-period loss -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row16R40Cells

open Row16R40Rates (rate)
open Erdos361.Row16

/-- The checked rational knot agrees with the reciprocal knot of the tiny loss. -/
theorem tinyKnotQ_val {h : ℕ} (hh : h ∈ Finset.Icc 5 15) :
    ((tinyKnotQ h).val : ℝ) = r40TinyKnot h := by
  have h5 : 5 ≤ h := (Finset.mem_Icc.mp hh).1
  have hpos : 0 < h := by omega
  have hR : (5 : ℝ) ≤ h := Nat.cast_le.mpr h5
  have hk : 1 / (h : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hR])
  rw [tinyKnotQ, NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero,
    NQ.val_ofFrac _ (by decide : 0 < 4), NQ.val_ofFrac _ hpos, Rat.cast_div, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_one, Nat.cast_ofNat,
    max_eq_left (sub_nonneg.mpr hk), r40TinyKnot]

private theorem tinyDeltaQ_val {h : ℕ} (hh : h ∈ Finset.Icc 5 15) :
    ((tinyDeltaQ h).val : ℝ) = r40TinyDelta h := by
  rw [tinyDeltaQ, NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero]
  change max (r40TinyDelta h) 0 = r40TinyDelta h
  exact max_eq_left (r40TinyDelta_nonneg hh)

private theorem sumQ_map_val (f : ℕ → NQ) (l : List ℕ) :
    ((sumQ (l.map f)).val : ℝ) = (l.map fun h => ((f h).val : ℝ)).sum := by
  induction l with
  | nil => simp [sumQ, NQ.val_ofNat]
  | cons h l ih => simp only [List.map_cons, sumQ, NQ.val_add, Rat.cast_add, List.sum_cons, ih]

private theorem tinyIndices_toFinset : tinyIndices.toFinset = Finset.Icc 5 15 := by
  ext h
  rw [List.mem_toFinset, Finset.mem_Icc]
  constructor
  · intro hh
    obtain ⟨j, hj, hEq⟩ := List.mem_range'.mp hh
    change j < 11 at hj
    change h = 5 + 1 * j at hEq
    omega
  · rintro ⟨hlo, hhi⟩
    exact List.mem_range'.mpr ⟨h - 5, by omega, by omega⟩

private theorem tinySum_val (f : ℕ → NQ) :
    ((sumQ (tinyIndices.map f)).val : ℝ) = ∑ h ∈ Finset.Icc 5 15, ((f h).val : ℝ) := by
  have hnodup : tinyIndices.Nodup := List.nodup_range'
  rw [sumQ_map_val, ← List.sum_toFinset _ hnodup, tinyIndices_toFinset]

private theorem tinyDropQ_val (w : NQ) :
    ((tinyDropQ w).val : ℝ) =
      ∑ h ∈ Finset.Icc 5 15, r40TinyDelta h * max 0 ((w.val : ℝ) - r40TinyKnot h) := by
  rw [tinyDropQ, tinySum_val]
  apply Finset.sum_congr rfl
  intro h hh
  rw [NQ.val_mul, Rat.cast_mul, tinyDeltaQ_val hh, NQ.val_tsub, Rat.cast_max, Rat.cast_sub,
    Rat.cast_zero, tinyKnotQ_val hh, max_comm]

private theorem tinyGainQ_val (w : NQ) :
    ((tinyGainQ w).val : ℝ) = r40TinyGain w.val := by
  rw [tinyGainQ, tinySum_val, r40TinyGain]
  apply Finset.sum_congr rfl
  intro h hh
  have hiff : (tinyKnotQ h).le w = true ↔ r40TinyKnot h ≤ (w.val : ℝ) := by
    rw [NQ.le_iff, ← Rat.cast_le (K := ℝ), tinyKnotQ_val hh]
  cases hc : (tinyKnotQ h).le w with
  | false =>
    have hn : ¬ r40TinyKnot h ≤ (w.val : ℝ) := fun h => by have := hiff.mpr h; simp [hc] at this
    simp only [Bool.cond_false, NQ.val_ofNat, Nat.cast_zero, Rat.cast_zero, ite_eq_right hn]
  | true =>
    rw [Bool.cond_true, ite_eq_left (hiff.mp hc), tinyDeltaQ_val hh]

/-- The checker computes the same tiny loss as the physical window argument
when the integrated drop does not exceed the base charge. -/
theorem tinyLossQ_val {U w : NQ} (h : (tinyDropQ w).le ((rate 4).mul w) = true) :
    ((tinyLossQ U w).val : ℝ) = r40TinyLoss U.val w.val := by
  have hiff : U.le (NQ.ofFrac 6 23) = true ↔ (U.val : ℝ) ≤ 6 / 23 := by
    rw [NQ.le_iff, ← Rat.cast_le (K := ℝ), NQ.val_ofFrac _ (by decide : 0 < 23), Rat.cast_div]
    norm_num
  have hDrop := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp h)
  unfold tinyLossQ
  cases hc : U.le (NQ.ofFrac 6 23) with
  | false =>
    have hn : ¬ (U.val : ℝ) ≤ 6 / 23 := fun h => by have := hiff.mpr h; simp [hc] at this
    rw [Bool.cond_false, NQ.val_add, Rat.cast_add, NQ.val_tsub, Rat.cast_max, Rat.cast_sub,
      Rat.cast_zero, max_eq_left (sub_nonneg.mpr hDrop), NQ.val_mul, Rat.cast_mul, NQ.val_mul, Rat.cast_mul, tinyGainQ_val,
      tinyDropQ_val, r40TinyLoss, ite_eq_right hn, r40TinyPrimitive]
    norm_num [tinyScale, NQ.val_ofFrac, pureRate]
  | true =>
    rw [Bool.cond_true, NQ.val_mul, Rat.cast_mul, r40TinyLoss, ite_eq_left (hiff.mp hc), pureRate]

end Erdos361.Certificates.Row16R40Cells
