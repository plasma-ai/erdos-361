module

public import Erdos361.Certificates.Row26Doubled.Ordinary

/-!
# Row 26 doubled gate: dual certificates at the composite orders

At the composite orders `25, 27, 45` the repeated and paired floors of the ordinary census
do not reach `e · 3/55`. A certificate for `m` occupied ranks is a list of rank words with natural
weights over a common denominator `D`. Each word passes the contracted rank tests, so its first
heights sum to at least `ℓ = 2993/5720`. The minimum `133/5720` pays for a rank covered by words
of total weight below `D`. The checker confirms the weighted width bound in units of `1/Q`.
-/

@[expose] public section

namespace Erdos361.Certificates.Row26Doubled

open Erdos361.A15 (contractedRank)

/-- The weighted multiplicity of rank `j` in the words of a certificate. -/
def wordLoad (words : List (List ℕ × ℕ)) (j : ℕ) : ℕ :=
  (words.map fun p => p.2 * p.1.count j).sum

/-- A word of ranks in `[1, m]` with nonnegative row bound that passes every contracted rank
test of order `e`. -/
def wordValid (e m : ℕ) (w : List ℕ) : Bool :=
  w.all (fun r => 1 ≤ r && r ≤ m) && decide (budgetUnits ≤ w.length * cutoffUnits) &&
    (divisors e).all fun d => decide (contractedRank e d ≤ (w.map fun r => r * d / e).sum)

/-- Check a dual certificate with denominator `D` at order `e` and `m` occupied ranks. -/
def checkComposite (e m D : ℕ) (words : List (List ℕ × ℕ)) : Bool :=
  decide (0 < D) && words.all (fun p => wordValid e m p.1) &&
    decide (D * (cutoffUnits - minimumUnits) +
      (words.map fun p => p.2 * (p.1.length * cutoffUnits - budgetUnits)).sum +
      ((List.range' 1 m).map fun j => D - wordLoad words j).sum * (cutoffUnits - minimumUnits) ≤
      D * e * capUnits)

/-- The composite orders. -/
def compositeOrders : List ℕ := [25, 27, 45]

/-- Some certificate of a list checks at order `e` and `m` occupied ranks. -/
def checkCompositeIn (certs : List (ℕ × ℕ × ℕ × List (List ℕ × ℕ))) (e m : ℕ) : Bool :=
  certs.any fun c => c.1 == e && c.2.1 == m && checkComposite e m c.2.2.1 c.2.2.2

/-- Read the facts of a checked certificate. -/
theorem composite_of_check {e m D : ℕ} {words : List (List ℕ × ℕ)}
    (hcheck : checkComposite e m D words = true) :
    0 < D ∧ (∀ p ∈ words, (∀ r ∈ p.1, 1 ≤ r ∧ r ≤ m) ∧
      budgetUnits ≤ p.1.length * cutoffUnits ∧
      ∀ d ∈ divisors e, contractedRank e d ≤ (p.1.map fun r => r * d / e).sum) ∧
    D * (cutoffUnits - minimumUnits) +
      (words.map fun p => p.2 * (p.1.length * cutoffUnits - budgetUnits)).sum +
      ((List.range' 1 m).map fun j => D - wordLoad words j).sum * (cutoffUnits - minimumUnits) ≤
      D * e * capUnits := by
  simp only [checkComposite, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨hD, hwords⟩, hbound⟩ := hcheck
  refine ⟨hD, fun p hp => ?_, hbound⟩
  have hw := hwords p hp
  simp only [wordValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨hr, hbud⟩, hd⟩ := hw
  exact ⟨fun r hr' => by simpa using hr r hr', hbud, hd⟩

/-- A checked list holds a checked certificate. -/
theorem exists_composite_of_check {certs : List (ℕ × ℕ × ℕ × List (List ℕ × ℕ))} {e m : ℕ}
    (hcheck : checkCompositeIn certs e m = true) :
    ∃ D words, checkComposite e m D words = true := by
  obtain ⟨c, -, hc⟩ := List.any_eq_true.mp hcheck
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨rfl, rfl⟩, hc⟩ := hc
  exact ⟨_, _, hc⟩

end Erdos361.Certificates.Row26Doubled
