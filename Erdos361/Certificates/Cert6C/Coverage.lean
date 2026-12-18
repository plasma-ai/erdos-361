module

public import Erdos361.Certificates.Cert6C.Domain
public import Erdos361.Certificates.Cert6C.Checker

/-! # Finite-domain coverage for the prime receiver tables -/

@[expose] public section

namespace Erdos361.Certificates.Cert6C

/-- A half support, a positive support and their weighted row certificate. -/
abbrev Branch := List ℕ × List ℕ × List WeightedRow

/-- The positive supports supplied by the data for a particular half support. -/
def tableSupports (table : List Branch) (T : Finset ℕ) : Finset (Finset ℕ) :=
  ((table.filter fun branch => decide (branch.1.toFinset = T)).map
    fun branch => branch.2.1.toFinset).toFinset

/-- A block's half support is identified by its first row. -/
def blockKey (block : List Branch) : Option (Finset ℕ) :=
  block.head?.map fun branch => branch.1.toFinset

/-- Each nonempty block covers all eligible subsets for its own half support. -/
def blockOK (e : ℕ) (block : List Branch) : Bool :=
  match blockKey block with
  | none => false
  | some T => decide ((eligible e T).powerset ⊆ tableSupports block T)

/-- Check only the half-support keys, leaving each block's subsets to its own check. -/
def domainOK (e : ℕ) (table : List (List Branch)) : Bool :=
  decide (pairedHalfSupports e ⊆ (table.filterMap blockKey).toFinset)

/-- The checked coverage picks a branch with exactly the actual mass and half supports. -/
theorem exists_branch_of_coverOK {e : ℕ} {table : List (List Branch)} {T Q : Finset ℕ}
    (he : 1 < e) (hodd : Odd e) (hc : domainOK e table = true)
    (hblocks : table.all (blockOK e) = true) (hT : T ∈ halfSupports e)
    (hQ : Q ⊆ eligible e T) :
    ∃ block ∈ table, ∃ t q rows, (t, q, rows) ∈ block ∧ t.toFinset = T ∧ q.toFinset = Q := by
  simp only [domainOK, decide_eq_true_eq] at hc
  obtain ⟨block, hb, hkey⟩ := List.mem_filterMap.mp
    (List.mem_toFinset.mp (hc (halfSupports_subset_paired he hodd hT)))
  have hcover := List.all_eq_true.mp hblocks block hb
  rw [blockOK, hkey, decide_eq_true_eq] at hcover
  have h := hcover (Finset.mem_powerset.mpr hQ)
  simp only [tableSupports, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at h
  obtain ⟨⟨t, q, rows⟩, ⟨hm, ht⟩, hq⟩ := h
  exact ⟨block, hb, t, q, rows, hm, ht, hq⟩

end Erdos361.Certificates.Cert6C
