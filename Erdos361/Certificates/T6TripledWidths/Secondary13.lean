module

public import Erdos361.Certificates.T6TripledWidths.Coverage13
public import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sort

/-! # Every width support on the repaired order-13 cores is checked -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The positive residues whose complement to the target is absent from the doubled core. -/
def secondaryEligible (c : Core) : List ℕ :=
  (List.range' 1 (c.order - 1)).filter fun r =>
    !(c.support.any fun x => c.support.any fun y => (r + x + y) % c.order == c.target)

/-- No two selected positive residues have a complement to the target in the core. -/
def secondaryPairOK (c : Core) (ls : List ℕ) : Bool :=
  ls.all fun x => ls.all fun y =>
    !(c.support.any fun z => (x + y + z) % c.order == c.target)

/-- All eligible supports passing the pair exclusion. -/
def secondarySupports (c : Core) : List (List ℕ) :=
  (secondaryEligible c).sublists.filter (secondaryPairOK c)

/-- Every secondary support is listed in the case table. -/
def secondaryCovered (b : Core × List Case) : Bool :=
  (secondarySupports b.1).all fun ls => b.2.any fun a => a.labels == ls

/-- A sorted list satisfying the individual and pair exclusions belongs to the census. -/
theorem mem_secondarySupports {c : Core} {ls : List ℕ} (hsort : ls.Pairwise (· < ·))
    (hrange : ∀ r ∈ ls, 0 < r ∧ r < c.order)
    (hsingle : ∀ r ∈ ls, ∀ x ∈ c.support, ∀ y ∈ c.support, (r + x + y) % c.order ≠ c.target)
    (hpair : ∀ x ∈ ls, ∀ y ∈ ls, ∀ z ∈ c.support, (x + y + z) % c.order ≠ c.target) :
    ls ∈ secondarySupports c := by
  have hsubset : ls ⊆ secondaryEligible c := by
    intro r hr
    have hb := hrange r hr
    refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    intro h
    obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
    obtain ⟨y, hy, h⟩ := List.any_eq_true.mp h
    exact hsingle r hr x hx y hy (Nat.eq_of_beq_eq_true h)
  have hsorted : (secondaryEligible c).Pairwise (· < ·) :=
    (List.pairwise_lt_range' (s := 1) (n := c.order - 1)).filter _
  have hsub := List.sublist_of_subperm_of_pairwise (List.subperm_of_subset hsort.nodup hsubset) hsort hsorted
  refine List.mem_filter.mpr ⟨List.mem_sublists.mpr hsub, ?_⟩
  rw [secondaryPairOK, List.all_eq_true]
  intro x hx
  rw [List.all_eq_true]
  intro y hy
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  intro h
  obtain ⟨z, hz, h⟩ := List.any_eq_true.mp h
  exact hpair x hx y hy z hz (Nat.eq_of_beq_eq_true h)

/-- The five repaired order-13 cores cover every support satisfying the label exclusions. -/
theorem secondary13_covered : (batches.filter fun b => b.1.order == 13).all secondaryCovered = true :=
  by decide +kernel

/-- A physical secondary support on a repaired order-13 core selects a checked width case. -/
theorem secondary13_lookup {b : Core × List Case} (hb : b ∈ batches) (ho : b.1.order = 13)
    {ls : List ℕ} (hsort : ls.Pairwise (· < ·)) (hrange : ∀ r ∈ ls, 0 < r ∧ r < b.1.order)
    (hsingle : ∀ r ∈ ls, ∀ x ∈ b.1.support, ∀ y ∈ b.1.support,
      (r + x + y) % b.1.order ≠ b.1.target)
    (hpair : ∀ x ∈ ls, ∀ y ∈ ls, ∀ z ∈ b.1.support,
      (x + y + z) % b.1.order ≠ b.1.target) :
    ∃ a ∈ b.2, a.labels = ls := by
  have hfilter : b ∈ batches.filter fun b => b.1.order == 13 :=
    List.mem_filter.mpr ⟨hb, by simp [ho]⟩
  have hcheck := List.all_eq_true.mp secondary13_covered b hfilter
  have hcases := List.all_eq_true.mp hcheck ls (mem_secondarySupports hsort hrange hsingle hpair)
  obtain ⟨a, ha, haq⟩ := List.any_eq_true.mp hcases
  exact ⟨a, ha, beq_iff_eq.mp haq⟩

end Erdos361.Certificates.T6TripledWidths
