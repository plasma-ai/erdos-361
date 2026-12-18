module

public import Erdos361.UpperBound.Anchors.A15.DoubledOrdinaryCensus
import Mathlib.Data.List.GetD

/-! # Endpoint rank checks for the Row 21 moving doubled gate -/

@[expose] public section

namespace Erdos361.Certificates.Row21Doubled

open A15

/-- The orders needing label-specific caps. -/
def specialOrders : List ℕ := [9, 11, 13, 17, 19]

/-- The bounded odd orders with rank costs, including the repaired composite orders. -/
def rankOrders : List ℕ :=
  (List.range' 9 292).filter fun e => e % 2 == 1 && 420 % e != 0 && !specialOrders.contains e

/-- The two occupied cardinalities that use a separate mixed word. -/
def repaired (e m : ℕ) : Bool := (e == 25 && m == 6) || (e == 27 && m == 7)

/-- A common denominator for the rank costs. -/
def denominator : ℕ := 500 * 232792560

/-- The minimum scale in units of the common denominator. -/
def minimumUnits : ℕ := 11 * 232792560

/-- The word cost in units of the common denominator. -/
def wordUnits : ℕ := 261 * 232792560

/-- The zero label or the floor of a repeated rank. -/
def floorUnits (h : ℕ) : ℕ := max minimumUnits (wordUnits / h)

private def rankCosts (e : ℕ) : List ℕ :=
  let ds := doubledDivisors e
  let costs := (List.range' 1 ((e - 1) / 2)).map fun j =>
    floorUnits (doubledRepetitionsUsing e j ds)
  doubledAccumulateWidths minimumUnits costs

private def payment (payments : List ℕ) (e m : ℕ) : ℕ :=
  let r := min m ((e - 1) / 2 - m)
  payments.getD r 0 + (m - r) * (wordUnits / 2)

/-- At cutoff `n / d`, the price of `m + 1` labels leaves at most the Row 21 benchmark. -/
def endpoint (n d e m cost : ℕ) : Prop :=
  (m + 1) * n * denominator * 55 ≤ e * denominator * (20 * n - 3 * d) + cost * 55 * d

instance (n d e m cost : ℕ) : Decidable (endpoint n d e m cost) := by
  unfold endpoint
  infer_instance

private def orderOK (e : ℕ) : Bool :=
  let payments := rankCosts e
  (List.range ((e - 1) / 2 + 1)).all fun m =>
    repaired e m || (decide (endpoint 3 10 e m (payment payments e m)) &&
      decide (endpoint 43 140 e m (payment payments e m)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem order_checks : rankOrders.all orderOK = true := by
  decide +kernel

/-- An admissible nonspecial bounded order occurs in the census. -/
theorem mem_rankOrders {e : ℕ} (he₀ : 9 ≤ e) (he₁ : e < 301) (hodd : Odd e)
    (hclass : ¬ e ∣ 420) (hspecial : e ∉ specialOrders) : e ∈ rankOrders := by
  have hmod : 420 % e ≠ 0 := fun h => hclass (Nat.dvd_of_mod_eq_zero h)
  simp [rankOrders, he₀, he₁, Nat.odd_iff.mp hodd, hmod, hspecial]

private theorem foldl_add_sum (xs : List ℕ) (a : ℕ) : xs.foldl (· + ·) a = a + xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]

private theorem doubledAccumulateWidths_eq_scanl (xs : List ℕ) (a : ℕ) :
    doubledAccumulateWidths a xs = xs.scanl (· + ·) a := by
  induction xs generalizing a <;> simp [doubledAccumulateWidths, List.scanl_cons, *]

private theorem rankCosts_getD {e r : ℕ} (hr : r ≤ (e - 1) / 2) :
    (rankCosts e).getD r 0 =
      minimumUnits + ∑ j ∈ Finset.Icc 1 r, floorUnits (doubledRepetitions e j) := by
  let L := (List.range' 1 ((e - 1) / 2)).map fun j => floorUnits (doubledRepetitions e j)
  have hi : r < (L.scanl (· + ·) minimumUnits).length := by
    simpa [L] using Nat.lt_succ_of_le hr
  have hscan : rankCosts e = L.scanl (· + ·) minimumUnits := by
    simp only [rankCosts, doubledAccumulateWidths_eq_scanl, L, doubledRepetitions]
  rw [hscan, List.getD_eq_getElem _ _ hi, List.getElem_scanl]
  unfold L
  rw [← List.map_take, List.take_range'_of_length_ge hr, foldl_add_sum,
    ← List.sum_toFinset _ (List.nodup_range' (step := 1)), List.toFinset_range'_1_1]

/-- Interpret the endpoint checks as the sum of the paid rank and pair costs. -/
theorem endpoint_costs {e m : ℕ} (he : e ∈ rankOrders) (hm : m ≤ (e - 1) / 2)
    (hrepair : repaired e m = false) :
    let r := min m ((e - 1) / 2 - m)
    let cost := minimumUnits + (∑ j ∈ Finset.Icc 1 r, floorUnits (doubledRepetitions e j)) +
      (m - r) * (wordUnits / 2)
    endpoint 3 10 e m cost ∧ endpoint 43 140 e m cost := by
  have horder := List.all_eq_true.mp order_checks e he
  unfold orderOK at horder
  have h := List.all_eq_true.mp horder m (List.mem_range.mpr (Nat.lt_succ_of_le hm))
  simp only [hrepair, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  dsimp only [payment] at h
  have hr : min m ((e - 1) / 2 - m) ≤ (e - 1) / 2 := (min_le_left _ _).trans hm
  rw [rankCosts_getD hr] at h
  exact h

end Erdos361.Certificates.Row21Doubled
