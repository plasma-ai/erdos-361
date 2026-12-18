module

public import Erdos361.Certificates.T4Generator.SplitData
public import Erdos361.Certificates.T4Generator.SplitsSound
public import Erdos361.UpperBound.Rows.Row19.Families

import Erdos361.UpperBound.Rows.Row19.FamilyRows
import Erdos361.UpperBound.Rows.Row19.SplitWords

/-! # Row 19 from the donor leaves

Every split of the ledger trees passes the kernel check `ledgerRuns_splitsOK`: it is a pair
split or the three-input split of a checked rank table. So at a profile above a run's benchmark
each split has its word row or one of its options (`pairSplit_holds`, `tripleSplit_holds`), and
a tree is covered once its donor leaves are. Row 19 then rests on the donor leaves alone
(`LedgerReceiverLeaves`). -/

@[expose] public section

open Filter

namespace Erdos361.Row19

open Erdos361.Certificates Erdos361.Certificates.T4Generator

/-- The donor leaves of every cell tree of the run bound the total whenever their context rows
hold, under an excess over the benchmark at the cutoff. -/
def ReceiverLeaves (r : Run) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      (r.benchmark.val : ℝ) < P r.cutoff.val → ∀ c ∈ r.cells,
        (c.lo.val : ℝ) ≤ a → a ≤ c.hi.val →
          c.tree.Receivers c.size (generatorWindows P a r.cutoff.val) r.benchmark.val c.rows

/-- The donor leaves of every ledger run. -/
def LedgerReceiverLeaves : Prop := ∀ r ∈ ledgerRuns, ReceiverLeaves r

/-- **Branch rows from the donor leaves.** In a ledger run, every split has its word row or one
of its options, so the trees are covered once their donor leaves are. -/
theorem branchRows_of_receiverLeaves {r : Run} (hr : r ∈ ledgerRuns) (hrec : ReceiverLeaves r) :
    BranchRows r := by
  intro U S P a hP hS hex c hc hclo hchi
  have hrun := List.all_eq_true.mp ledgerRuns_ok r hr
  simp only [runOK, Bool.and_eq_true, List.all_eq_true] at hrun
  have hcell := hrun.1.1.1 c hc
  have hreach : (r.cutoff.val : ℝ) ≤ (c.size + 1) * c.lo.val := by
    have := cutoff_le_size hcell
    push_cast at this
    exact this
  have hlohi : (c.lo.val : ℝ) ≤ c.hi.val := by
    simp only [cellOK, Bool.and_eq_true] at hcell
    exact cast_le hcell.2
  have hlo : (0 : ℝ) < c.lo.val := by
    have helem := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_elementaryOK r hr) c hc
    simp only [Bool.and_eq_true] at helem
    have h := (NQ.lt_iff _ _).mp helem.1
    rw [NQ.val_ofNat] at h
    exact_mod_cast h
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun n hn => hn.1
  have hsplits := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_splitsOK r hr) c hc
  refine Tree.covered_of_splits (fun word rhs options hok => ?_) c.rows c.tree hsplits
    (hrec U S P a hP hS hex c hc hclo hchi)
  rcases Bool.or_eq_true_iff.mp hok with hp | ht
  · obtain ⟨i, j, g, h, k, J, trim, hf, t, ht, hth, htk, htJ, hcov⟩ := pairSplitOK_sound hlohi hp
    exact pairSplit_holds hP h420 hlo hclo hchi hreach hf (List.all_eq_true.mp pairTables_ok t ht)
      hth htk htJ hcov
  · obtain ⟨t, htt, hf, hcov⟩ := tripleSplitOK_sound hlohi ht
    exact tripleSplit_holds hP h420 hlo hclo hchi hreach hf
      (List.all_eq_true.mp tripleTables_ok t htt) hcov

/-- **Row 19 from the donor leaves.** Row 19 holds once the donor leaves of the ledger runs
bound their totals. -/
theorem holds_of_receiverLeaves (h : LedgerReceiverLeaves) :
    (⟨420, 2 / 9, 19 / 80, 3 / 11, -3 / 110⟩ : MiddleRow).Holds :=
  holds_of_branchRows fun r hr => branchRows_of_receiverLeaves hr (h r hr)

end Erdos361.Row19
