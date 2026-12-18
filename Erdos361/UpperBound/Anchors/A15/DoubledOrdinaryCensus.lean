module

public import Erdos361.UpperBound.Anchors.A15.ContractedRank
import Mathlib.Data.List.GetD
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Integer census for bounded ordinary doubled quotients -/

@[expose] public section

namespace Erdos361.A15

/-- The seven orders requiring an additional physical argument. -/
def doubledExceptionalOrders : List ℕ := [9, 11, 13, 17, 19, 25, 27]

/-- The remaining odd quotients below the large-order threshold. -/
def ordinaryDoubledOrders : List ℕ :=
  (List.range' 9 150).filter fun e => e % 2 == 1 && 420 % e != 0 && !doubledExceptionalOrders.contains e

/-- The divisor orders that can carry a nonzero target. -/
def doubledDivisors (e : ℕ) : List ℕ :=
  (List.range' 9 (e - 8)).filter fun d => e % d == 0 && 420 % d != 0

/-- Round each possible width upwards in units of `10⁻⁸`. Index zero is
used when the minimum scale gives the only available floor. -/
def doubledWidthUnits (h : ℕ) : ℕ :=
  ([27202598, 0, 3552598, 12335931, 16727598, 19362598, 21119265, 22374026, 23315098,
    24047042, 24632598, 25111689, 25510931, 25848752, 26138312, 26389265, 26608848,
    26802598, 26974820, 27128914] : List ℕ).getD h 27202598

/-- Test one rank and repetition count against the supplied divisor list. -/
def doubledRepeatedRankTest (e j h : ℕ) (ds : List ℕ) : Bool :=
  ds.all fun d => decide (contractedRank e d ≤ h * (j * d / e))

/-- Search for a useful multiplicity using an already computed divisor list. -/
def doubledRepetitionsUsing (e j : ℕ) (ds : List ℕ) : ℕ :=
  ((List.range' 1 19).find? fun h => doubledRepeatedRankTest e j h ds).getD 0

/-- The first useful multiplicity passing all the divisor rank tests. A
multiplicity at least twenty gives a weaker floor than `27/1000`. -/
def doubledRepetitions (e j : ℕ) : ℕ := doubledRepetitionsUsing e j (doubledDivisors e)

/-- Compute a width prefix sum by direct recursion on integer samples. -/
def doubledAccumulateWidths (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | w :: ws => a :: doubledAccumulateWidths (Nat.add a w) ws

/-- Cumulative rounded widths through each rank, including the zero label. -/
def doubledWidthScan (e : ℕ) : List ℕ :=
  let ds := doubledDivisors e
  let slots := (List.range' 1 ((e - 1) / 2)).map fun j => doubledWidthUnits (doubledRepetitionsUsing e j ds)
  doubledAccumulateWidths (doubledWidthUnits 0) slots

/-- Check the width cap at every occupied cardinality in this quotient. -/
def checkOrdinaryDoubledOrder (e : ℕ) : Bool :=
  let widths := doubledWidthScan e
  let s := (e - 1) / 2
  (List.range (s + 1)).all fun m =>
    let r := min m (s - m)
    decide (56 * (widths.getD r 0 + (m - r) * doubledWidthUnits 2) ≤ 3 * 100000000 * e)

/-- Check the same rank budget at a single occupied cardinality. -/
def checkDoubledCardinality (e m : ℕ) : Bool :=
  let r := min m ((e - 1) / 2 - m)
  decide (56 * ((doubledWidthScan e).getD r 0 + (m - r) * doubledWidthUnits 2) ≤ 3 * 100000000 * e)

/-- Every admissible bounded order outside the exceptional list is checked. -/
theorem mem_ordinaryDoubledOrders {e : ℕ} (he₉ : 9 ≤ e) (he₁₅₉ : e < 159)
    (hodd : Odd e) (h420 : ¬ e ∣ 420) (hex : e ∉ doubledExceptionalOrders) :
    e ∈ ordinaryDoubledOrders := by
  have hn : 420 % e ≠ 0 := fun h => h420 (Nat.dvd_of_mod_eq_zero h)
  simp [ordinaryDoubledOrders, he₉, he₁₅₉, Nat.odd_iff.mp hodd, hn, hex]

/-- Every stored multiplicity is at most nineteen. -/
theorem doubledRepetitions_le (e j : ℕ) : doubledRepetitions e j ≤ 19 := by
  unfold doubledRepetitions doubledRepetitionsUsing
  cases h : (List.range' 1 19).find? (fun h => doubledRepeatedRankTest e j h (doubledDivisors e)) with
  | none => simp
  | some k =>
    have hk := List.mem_range'_1.mp (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]
    omega

private theorem doubledDivisors_mem {e d : ℕ} (he : 0 < e) (hd : d ∣ e) (hodd : Odd d)
    (h420 : ¬ d ∣ 420) : d ∈ doubledDivisors e := by
  have h₉ : 9 ≤ d := by
    by_contra! h
    interval_cases d <;> first | exact h420 (by decide) | norm_num [Nat.odd_iff] at hodd
  have hle := Nat.le_of_dvd he hd
  have hR : d < 9 + (e - 8) := by omega
  have hne : 420 % d ≠ 0 := fun h => h420 (Nat.dvd_of_mod_eq_zero h)
  simp [doubledDivisors, h₉, hR, Nat.mod_eq_zero_of_dvd hd, hne]

/-- A positive stored multiplicity passes the rank test in every admissible
quotient divisor. -/
theorem doubledRepetitions_hit {e j d : ℕ} (he : Odd e) (hd : d ∣ e) (h420 : ¬ d ∣ 420)
    (hpos : 0 < doubledRepetitions e j) :
    contractedRank e d ≤ doubledRepetitions e j * (j * d / e) := by
  have hdodd : Odd d := by
    obtain ⟨q, hq⟩ := hd
    rw [hq] at he
    exact Nat.Odd.of_mul_left he
  have he₀ : 0 < e := by obtain ⟨m, hm⟩ := he; omega
  unfold doubledRepetitions doubledRepetitionsUsing at hpos ⊢
  cases h : (List.range' 1 19).find? (fun h => doubledRepeatedRankTest e j h (doubledDivisors e)) with
  | none => simp [h] at hpos
  | some k =>
    have hh := (List.find?_eq_some_iff_append.mp h).1
    have hcheck := List.all_eq_true.mp hh d (doubledDivisors_mem he₀ hd hdodd h420)
    exact of_decide_eq_true hcheck

private theorem foldl_add_sum (xs : List ℕ) (a : ℕ) : xs.foldl (· + ·) a = a + xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]

private theorem doubledAccumulateWidths_eq_scanl (xs : List ℕ) (a : ℕ) :
    doubledAccumulateWidths a xs = xs.scanl (· + ·) a := by
  induction xs generalizing a <;> simp [doubledAccumulateWidths, List.scanl_cons, *]

private theorem widthScan_getD {e r : ℕ} (hr : r ≤ (e - 1) / 2) :
    (doubledWidthScan e).getD r 0 = doubledWidthUnits 0 +
      ∑ j ∈ Finset.Icc 1 r, doubledWidthUnits (doubledRepetitions e j) := by
  let L := (List.range' 1 ((e - 1) / 2)).map fun j => doubledWidthUnits (doubledRepetitions e j)
  have hscan : doubledWidthScan e = L.scanl (· + ·) (doubledWidthUnits 0) := by
    simp only [doubledWidthScan, doubledAccumulateWidths_eq_scanl, L, doubledRepetitions]
  have hi : r < (L.scanl (· + ·) (doubledWidthUnits 0)).length := by
    simpa [L] using Nat.lt_succ_of_le hr
  rw [hscan, List.getD_eq_getElem _ _ hi, List.getElem_scanl]
  unfold L
  rw [← List.map_take, List.take_range'_of_length_ge hr, foldl_add_sum,
    ← List.sum_toFinset _ (List.nodup_range' (step := 1)), List.toFinset_range'_1_1]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem checked_ordinary_census : ordinaryDoubledOrders.all checkOrdinaryDoubledOrder = true := by
  decide +kernel

/-- Every admissible cardinality in an ordinary order passes the checker. -/
theorem ordinaryDoubledCardinality_checked {e m : ℕ} (he : e ∈ ordinaryDoubledOrders)
    (hm : m ≤ (e - 1) / 2) : checkDoubledCardinality e m = true := by
  have hcheck := List.all_eq_true.mp checked_ordinary_census e he
  unfold checkOrdinaryDoubledOrder at hcheck
  exact List.all_eq_true.mp hcheck m (List.mem_range.mpr (by omega))

/-- Interpret the checked integer budget at one occupied cardinality. -/
theorem doubledCensusAt_of_check {e m : ℕ} (hm : m ≤ (e - 1) / 2)
    (hcheck : checkDoubledCardinality e m = true) :
    let r := min m ((e - 1) / 2 - m)
    56 * (doubledWidthUnits 0 + (∑ j ∈ Finset.Icc 1 r, doubledWidthUnits (doubledRepetitions e j)) +
      (m - r) * doubledWidthUnits 2) ≤ 3 * 100000000 * e := by
  unfold checkDoubledCardinality at hcheck
  have hc := of_decide_eq_true hcheck
  rw [widthScan_getD ((min_le_left _ _).trans hm)] at hc
  exact hc

/-- The exact rounded integer budget at each admissible ordinary cardinality. -/
theorem ordinaryDoubledCensus {e m : ℕ} (he : e ∈ ordinaryDoubledOrders) (hm : m ≤ (e - 1) / 2) :
    let r := min m ((e - 1) / 2 - m)
    56 * (doubledWidthUnits 0 + (∑ j ∈ Finset.Icc 1 r, doubledWidthUnits (doubledRepetitions e j)) +
      (m - r) * doubledWidthUnits 2) ≤ 3 * 100000000 * e :=
  doubledCensusAt_of_check hm (ordinaryDoubledCardinality_checked he hm)

end Erdos361.A15
