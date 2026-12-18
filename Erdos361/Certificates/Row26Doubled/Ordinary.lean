module

public import Erdos361.UpperBound.Anchors.A15.ContractedRank
public import Mathlib.Data.List.GetD
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Row 26 doubled gate: the ordinary rank census

The moving doubled gate of row 26 bounds the width sum of a contracted doubled quotient of odd
order `e` through the cutoff `7/23` by `e · 3/55`, from the minimum `A = 133/5720`, the
repeated-rank floors `ℓ/h` and the paired floor `ℓ/2`, `ℓ = 2993/5720`.
This census checks the bound at the 129 odd orders `e < 301` outside the divisors of `4620` and
the seven exceptional orders. Widths are exact integers in units of `1/Q`, with
`Q = 23 · 5720 · lcm(1, …, 22)`.
-/

@[expose] public section

namespace Erdos361.Certificates.Row26Doubled

open Erdos361.A15 (contractedRank)

/-- The common width denominator `Q = 23 · 5720 · lcm(1, …, 22)`. -/
def unitScale : ℕ := 23 * 5720 * 232792560

/-- The cutoff `7/23` in units of `1/Q`. -/
def cutoffUnits : ℕ := unitScale / 23 * 7

/-- The minimum `133/5720` in units of `1/Q`. -/
def minimumUnits : ℕ := unitScale / 5720 * 133

/-- The word-cost floor `2993/5720` in units of `1/Q`. -/
def budgetUnits : ℕ := unitScale / 5720 * 2993

/-- The benchmark `3/55` in units of `1/Q`. -/
def capUnits : ℕ := unitScale / 55 * 3

/-- The width `7/23 - max(133/5720, ℓ/h)` of a rank with repeated floor `ℓ/h`, or
`7/23 - 133/5720` when `h = 0`, in units of `1/Q`. -/
def widthUnits (h : ℕ) : ℕ :=
  if h = 0 then cutoffUnits - minimumUnits else cutoffUnits - max minimumUnits (budgetUnits / h)

/-- The repeated-rank widths are exact: `Q (7/23 - ℓ/h) h + Q ℓ = Q (7/23) h` for `2 ≤ h ≤ 22`. -/
theorem widthUnits_mul {h : ℕ} (hh : 2 ≤ h) (hmax : h ≤ 22) :
    widthUnits h * h + budgetUnits = cutoffUnits * h := by
  interval_cases h <;> decide +kernel

/-- The seven orders closed separately. -/
def exceptionalOrders : List ℕ := [9, 13, 17, 19, 25, 27, 45]

/-- The odd orders below `301` outside the divisors of `4620` and the exceptional orders. -/
def ordinaryOrders : List ℕ :=
  (List.range' 9 292).filter fun e =>
    e % 2 == 1 && 4620 % e != 0 && !exceptionalOrders.contains e

/-- The divisors of `e` outside the divisors of `4620`. -/
def divisors (e : ℕ) : List ℕ :=
  (List.range' 2 (e - 1)).filter fun d => e % d == 0 && 4620 % d != 0

/-- Test one rank and repetition count against the supplied divisor list. -/
def repeatedRankTest (e j h : ℕ) (ds : List ℕ) : Bool :=
  ds.all fun d => decide (contractedRank e d ≤ h * (j * d / e))

/-- The least repetition count through `22` passing every divisor test, or `0`. -/
def repetitionsUsing (e j : ℕ) (ds : List ℕ) : ℕ :=
  ((List.range' 1 22).find? fun h => repeatedRankTest e j h ds).getD 0

/-- The least repetition count through `22` passing the tests of every divisor of `e`. -/
def repetitions (e j : ℕ) : ℕ := repetitionsUsing e j (divisors e)

/-- Prefix sums by direct recursion on integer samples. -/
def accumulateWidths (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | w :: ws => a :: accumulateWidths (Nat.add a w) ws

/-- Cumulative widths through each rank, including the zero label. -/
def widthScan (e : ℕ) : List ℕ :=
  let ds := divisors e
  let slots := (List.range' 1 ((e - 1) / 2)).map fun j => widthUnits (repetitionsUsing e j ds)
  accumulateWidths (widthUnits 0) slots

/-- Check the width cap at every occupied cardinality of an order. -/
def checkOrder (e : ℕ) : Bool :=
  let widths := widthScan e
  let s := (e - 1) / 2
  (List.range (s + 1)).all fun m =>
    let r := min m (s - m)
    decide (widths.getD r 0 + (m - r) * widthUnits 2 ≤ e * capUnits)

/-- Every admissible order below `301` outside the exceptional list is in the census. -/
theorem mem_ordinaryOrders {e : ℕ} (he₉ : 9 ≤ e) (he : e < 301) (hodd : Odd e)
    (h4620 : ¬ e ∣ 4620) (hex : e ∉ exceptionalOrders) : e ∈ ordinaryOrders := by
  have hn : 4620 % e ≠ 0 := fun h => h4620 (Nat.dvd_of_mod_eq_zero h)
  simp [ordinaryOrders, he₉, he, Nat.odd_iff.mp hodd, hn, hex]

/-- Every stored repetition count is at most twenty-two. -/
theorem repetitions_le (e j : ℕ) : repetitions e j ≤ 22 := by
  unfold repetitions repetitionsUsing
  cases h : (List.range' 1 22).find? (fun h => repeatedRankTest e j h (divisors e)) with
  | none => simp
  | some k =>
    have hk := List.mem_range'_1.mp (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]
    omega

/-- Every divisor of `e` outside the divisors of `4620` is listed. -/
theorem divisors_mem {e d : ℕ} (he : 0 < e) (hd₁ : 1 < d) (hd : d ∣ e)
    (h4620 : ¬ d ∣ 4620) : d ∈ divisors e := by
  have hle := Nat.le_of_dvd he hd
  have hR : d < 2 + (e - 1) := by omega
  have hne : 4620 % d ≠ 0 := fun h => h4620 (Nat.dvd_of_mod_eq_zero h)
  simp [divisors, hR, Nat.mod_eq_zero_of_dvd hd, hne]
  omega

/-- A positive stored repetition count passes the rank test in every admissible divisor. -/
theorem repetitions_hit {e j d : ℕ} (he : 0 < e) (hd₁ : 1 < d) (hd : d ∣ e)
    (h4620 : ¬ d ∣ 4620) (hpos : 0 < repetitions e j) :
    contractedRank e d ≤ repetitions e j * (j * d / e) := by
  unfold repetitions repetitionsUsing at hpos ⊢
  cases h : (List.range' 1 22).find? (fun h => repeatedRankTest e j h (divisors e)) with
  | none => simp [h] at hpos
  | some k =>
    have hh := (List.find?_eq_some_iff_append.mp h).1
    have hcheck := List.all_eq_true.mp hh d (divisors_mem he hd₁ hd h4620)
    simpa only [h, Option.getD_some] using of_decide_eq_true hcheck

private theorem foldl_add_sum (xs : List ℕ) (a : ℕ) : xs.foldl (· + ·) a = a + xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]

private theorem accumulateWidths_eq_scanl (xs : List ℕ) (a : ℕ) :
    accumulateWidths a xs = xs.scanl (· + ·) a := by
  induction xs generalizing a <;> simp [accumulateWidths, List.scanl_cons, *]

private theorem widthScan_getD {e r : ℕ} (hr : r ≤ (e - 1) / 2) :
    (widthScan e).getD r 0 = widthUnits 0 +
      ∑ j ∈ Finset.Icc 1 r, widthUnits (repetitions e j) := by
  let L := (List.range' 1 ((e - 1) / 2)).map fun j => widthUnits (repetitions e j)
  have hscan : widthScan e = L.scanl (· + ·) (widthUnits 0) := by
    simp only [widthScan, accumulateWidths_eq_scanl, L, repetitions]
  have hi : r < (L.scanl (· + ·) (widthUnits 0)).length := by
    simpa [L] using Nat.lt_succ_of_le hr
  rw [hscan, List.getD_eq_getElem _ _ hi, List.getElem_scanl]
  unfold L
  rw [← List.map_take, List.take_range'_of_length_ge hr, foldl_add_sum,
    ← List.sum_toFinset _ (List.nodup_range' (step := 1)), List.toFinset_range'_1_1]

/-- Interpret the checked integer budget of an order at one occupied cardinality. -/
theorem census_of_check {e m : ℕ} (hcheck : checkOrder e = true) (hm : m ≤ (e - 1) / 2) :
    let r := min m ((e - 1) / 2 - m)
    widthUnits 0 + (∑ j ∈ Finset.Icc 1 r, widthUnits (repetitions e j)) +
      (m - r) * widthUnits 2 ≤ e * capUnits := by
  unfold checkOrder at hcheck
  have hc := of_decide_eq_true (List.all_eq_true.mp hcheck m (List.mem_range.mpr (by omega)))
  rw [widthScan_getD ((min_le_left _ _).trans hm)] at hc
  exact hc

end Erdos361.Certificates.Row26Doubled
