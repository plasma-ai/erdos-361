module

public import Erdos361.Certificates.LowBandsDense.Doubling
public import Erdos361.Certificates.LowBandsDense.TreeSound
import Erdos361.Certificates.Dense.Sound
import Mathlib.Data.List.Sublists

/-!
# Soundness of the doubling condition

If a dense label has an unoccupied double, its two copies give a strict closure row.
The remaining branches are exactly the subsets of the labels with occupied doubles.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Kernel

open Dense.Kernel (mem mem_iff sum_eq)

variable {d b k : ℕ} {top : Bool} {tn td cn cd : ℕ} {A D : List ℕ} {c : Option ℕ}

/-- The two copies of a dense label put load two on that label, the whole row budget. -/
private theorem strict_double {r : ℕ} (hr : r ∈ A) (hrD : r ∈ D)
    (hmiss : mem (Nat.mod (Nat.add r r) d) A = false) :
    branchOK d b tn td cn cd A D c (.strict ⟨1, 0, 0, [r, r]⟩) = true := by
  let row : Row := ⟨1, 0, 0, [r, r]⟩
  have hcoef : coef row r = 2 := by simp [coef_eq, row]
  have hdense : 2 ≤ denseCoef row D := by
    rw [denseCoef, sum_eq, ← hcoef]
    exact List.le_sum_of_mem (List.mem_map_of_mem hrD)
  change strictOK d b tn td A D c row = true
  rw [strictOK, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨?_, Or.inr ?_⟩
  · have hmem := (mem_iff r A).mpr hr
    simpa [valid, row, wordOK, hmem, sum_eq, Nat.add_eq, Nat.blt_eq] using hmiss
  · rw [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true]
    refine ⟨?_, r, hrD, ?_⟩
    · change tn * 2 ≤ tn * denseCoef row D + td * 0
      simpa using Nat.mul_le_mul_left tn hdense
    · rw [Nat.blt_eq, hcoef]
      decide

private theorem subsets_eq (A : List ℕ) : subsets A = A.sublists' := by
  induction A with
  | nil => rfl
  | cons r A ih => rw [subsets, ih, List.sublists'_cons]

/-- Assemble one certificate for every supplied branch. -/
private theorem exists_branchesOK : ∀ {Ds : List (List ℕ)},
    (∀ D ∈ Ds, ∃ br, branchOK d b tn td cn cd A D c br = true) →
    ∃ brs, branchesOK d b tn td cn cd A c Ds brs = true
  | [], _ => ⟨[], rfl⟩
  | D :: Ds, h => by
    obtain ⟨br, hbr⟩ := h D List.mem_cons_self
    obtain ⟨brs, hbrs⟩ := exists_branchesOK fun D hD => h D (List.mem_cons_of_mem _ hD)
    exact ⟨br :: brs, by rw [branchesOK, hbr, hbrs, Bool.and_self]⟩

/-- Restore the branches excluded by the doubling condition. -/
private theorem exists_branchesOK_of_doubles {brs : List Branch}
    (h : branchesOK d b tn td cn cd A c (subsets (doubleLabels d A)) brs = true) :
    ∃ brs, branchesOK d b tn td cn cd A c (subsets A) brs = true := by
  refine exists_branchesOK fun D hD => ?_
  rw [subsets_eq, List.mem_sublists'] at hD
  by_cases hkeep : ∀ r ∈ D, mem (Nat.mod (Nat.add r r) d) A = true
  · refine branchOK_of_branchesOK h D ?_
    rw [subsets_eq, List.mem_sublists', doubleLabels]
    simpa only [List.filter_eq_self.mpr hkeep] using
      hD.filter (fun r => mem (Nat.mod (Nat.add r r) d) A)
  · push Not at hkeep
    obtain ⟨r, hr, hmiss⟩ := hkeep
    exact ⟨_, strict_double (hD.subset hr) hr (Bool.eq_false_iff.mpr hmiss)⟩

/-- The shortened lists supply certificates for the original checker. -/
private theorem exists_checkAll_of_checkDoubles :
    ∀ {ps : List (List ℕ × Option ℕ)} {certs : List (List Branch)},
      checkDoubles d b tn td cn cd ps certs = true →
        ∃ certs, checkAll d b tn td cn cd ps certs = true
  | [], _, _ => ⟨[], rfl⟩
  | _ :: _, [], h => by simp [checkDoubles] at h
  | (E, c) :: ps, brs :: rest, h => by
    rw [checkDoubles, Bool.and_eq_true] at h
    obtain ⟨bs, hbs⟩ := exists_branchesOK_of_doubles h.1
    obtain ⟨certs, hcerts⟩ := exists_checkAll_of_checkDoubles h.2
    exact ⟨bs :: certs, by rw [checkAll, hbs, hcerts, Bool.and_self]⟩

/-- A passing check with the doubling condition passes every LP of the supports. -/
theorem passes_of_checkDoubles {L : List (List ℕ)} {certs : List (List Branch)}
    (h : checkDoubles d b tn td cn cd (lps d b k top L) certs = true) :
    Passes d b k top tn td cn cd L := by
  obtain ⟨_, hfull⟩ := exists_checkAll_of_checkDoubles h
  exact passes_of_checkAll hfull

end Erdos361.Certificates.LowBandsDense.Kernel
