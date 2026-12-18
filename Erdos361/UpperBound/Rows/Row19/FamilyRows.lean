module

public import Erdos361.UpperBound.Rows.Row19.Families

import Erdos361.UpperBound.Rows.Row19.Block
import Erdos361.UpperBound.Rows.Row19.EarlyTop
import Erdos361.UpperBound.Rows.Row19.Prefix
import Erdos361.UpperBound.Rows.Row19.Pure

/-! # Row 19 from the branch rows

The four physical families of base rows, block, pure, prefix and early top, hold in every
ledger run. So row 19 follows from the branch hypotheses of the ledger trees alone: the pair
splits, the triple words and the donor leaves. -/

@[expose] public section

namespace Erdos361.Row19

open Erdos361.Certificates.T4Generator

/-- **Row 19 from the branch rows.** Row 19 holds once the branch hypotheses of the ledger runs
hold. -/
theorem holds_of_branchRows (hb : LedgerBranchRows) :
    (⟨420, 2 / 9, 19 / 80, 3 / 11, -3 / 110⟩ : MiddleRow).Holds := by
  refine holds_of_families (fun f hf => ?_) hb
  simp only [physicalFamilies, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ledgerFamilyRows_block
  · exact ledgerFamilyRows_pure
  · exact ledgerFamilyRows_prefixCap
  · exact ledgerFamilyRows_earlyTop

end Erdos361.Row19
