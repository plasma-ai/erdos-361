module

public import Erdos361.Certificates.T6TripledWidths.Checker
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Check all proper subsets by dropping one individual cap -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The entire list of eligible nonzero labels and one with minimum cap. -/
structure ProperCover where
  /-- The full eligible nonzero support. -/
  labels : List ℕ
  /-- A label with least individual cap among the eligible nonzero labels. -/
  leastCap : ℕ

/-- Check that subtracting the smallest cap from the full cap sum fits the benchmark. -/
def properOK (c : Core) (b : ProperCover) : Bool :=
  Nat.blt 0 c.order && Nat.blt 0 c.denominator && b.labels.contains b.leastCap &&
    b.labels.all (fun i => decide (0 ≤ c.cap i) && decide (c.cap b.leastCap ≤ c.cap i)) &&
    decide (56 * (c.cap 0 + (b.labels.map c.cap).sum - c.cap b.leastCap) < c.benchmark)

private theorem sublist_sum_drop {f : ℕ → ℝ} {m : ℝ} {xs ys : List ℕ}
    (hsub : xs.Sublist ys) (hnonneg : ∀ i ∈ ys, 0 ≤ f i) (hmin : ∀ i ∈ ys, m ≤ f i) :
    (xs.map f).sum ≤ (ys.map f).sum ∧
      (xs.length < ys.length → m + (xs.map f).sum ≤ (ys.map f).sum) := by
  induction hsub with
  | slnil => simp
  | cons i hsub ih =>
    have htail := ih (fun j hj => hnonneg j (List.mem_cons_of_mem _ hj))
      (fun j hj => hmin j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons]
    exact ⟨by linarith [htail.1, hnonneg i (by simp)],
      fun _ => by linarith [htail.1, hmin i (by simp)]⟩
  | cons_cons i hsub ih =>
    have htail := ih (fun j hj => hnonneg j (List.mem_cons_of_mem _ hj))
      (fun j hj => hmin j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_lt_add_iff_right]
    exact ⟨by linarith [htail.1], fun h => by linarith [htail.2 h]⟩

/-- A checked minimum-cap comparison bounds all strictly shorter subsequences of the
eligible labels from their individual physical caps. -/
theorem proper_sound {c : Core} {b : ProperCover} (hcheck : properOK c b = true)
    {labels : List ℕ} (hsub : labels.Sublist b.labels) (hshort : labels.length < b.labels.length)
    {m : ℕ → ℝ} (hcaps : ∀ i ∈ 0 :: labels, m i ≤ (c.cap i : ℝ)) :
    ((0 :: labels).map m).sum / c.denominator / c.order < 3 / 56 := by
  simp only [properOK, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨ho, hd⟩, _⟩, hcap⟩, hnum⟩ := hcheck
  have ho' : (0 : ℝ) < c.order := by exact_mod_cast ho
  have hd' : (0 : ℝ) < c.denominator := by exact_mod_cast hd
  have hnonneg (i : ℕ) (hi : i ∈ b.labels) : 0 ≤ (c.cap i : ℝ) := by
    exact_mod_cast (hcap i hi).1
  have hmin (i : ℕ) (hi : i ∈ b.labels) : (c.cap b.leastCap : ℝ) ≤ (c.cap i : ℝ) := by
    exact_mod_cast (hcap i hi).2
  have hdrop := (sublist_sum_drop hsub hnonneg hmin).2 hshort
  have hmass := List.sum_le_sum hcaps
  have hnum' : 56 * ((c.cap 0 : ℝ) + ((b.labels.map c.cap).sum : ℝ) - (c.cap b.leastCap : ℝ)) <
      (c.benchmark : ℝ) := by exact_mod_cast hnum
  simp only [Int.cast_list_sum, List.map_map, Function.comp_def] at hnum'
  have hscore : ((0 :: labels).map m).sum < (c.benchmark : ℝ) / 56 := by
    simp only [List.map_cons, List.sum_cons] at hmass ⊢
    linarith
  rw [div_lt_iff₀ ho', div_lt_iff₀ hd']
  convert hscore using 1
  push_cast [Core.benchmark]
  ring

end Erdos361.Certificates.T6TripledWidths
