module

public import Erdos361.Certificates.Cert6C.Coverage
import Erdos361.Certificates.Cert6C.Sound

/-! # Checked receiver tables with specified cutoffs and budgets -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Cert6C

/-- Check the support coverage and weighted comparison for a half support. -/
def checkBlockAt (e : ℕ) (s lo C zeroBound B : NQ) (allowDense : Bool) (block : List Branch) : Bool :=
  blockOK e block && block.all (fun (T, Q, rows) => branchOKAt e T Q s lo C zeroBound B rows allowDense)

/-- Check all half supports and their positive support branches. -/
def checkTableAt (e : ℕ) (s lo C zeroBound B : NQ) (allowDense : Bool) (table : List (List Branch)) : Bool :=
  domainOK e table && table.all (checkBlockAt e s lo C zeroBound B allowDense)

/-- A checked table bounds the full prefix mass at its cutoff. -/
theorem bound_of_tableAt {e : ℕ} {s lo C zeroBound B : NQ} {allowDense : Bool}
    {table : List (List Branch)} {T Q : Finset ℕ} {m : ℕ → ℝ}
    (he : 1 < e) (hodd : Odd e) (hcheck : checkTableAt e s lo C zeroBound B allowDense table = true)
    (hT : T ∈ halfSupports e) (hQ : Q ⊆ eligible e T)
    (hrows : ReceiverRows e T.toList Q.toList s.val lo.val C.val zeroBound.val m) :
    ∑ r ∈ insert 0 Q, m r ≤ (e : ℝ) * B.val := by
  have hsplit : domainOK e table = true ∧ table.all (checkBlockAt e s lo C zeroBound B allowDense) = true :=
    Bool.and_eq_true_iff.mp hcheck
  have hblocks : table.all (blockOK e) = true := List.all_eq_true.mpr fun b hb =>
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hsplit.2 b hb)).1
  obtain ⟨b, hb, t, q, rows, hmem, ht, hq⟩ := exists_branch_of_coverOK he hodd hsplit.1 hblocks hT hQ
  have hdata := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hsplit.2 b hb)).2
  have hbranch := List.all_eq_true.mp hdata (t, q, rows) hmem
  have hrows' : ReceiverRows e t q s.val lo.val C.val zeroBound.val m :=
    receiverRows_of_toFinset (by simpa using ht.symm) (by simpa using hq.symm) hrows
  simpa only [hq] using branchOKAt_sound hbranch hrows'

end Erdos361.Certificates.Cert6C
