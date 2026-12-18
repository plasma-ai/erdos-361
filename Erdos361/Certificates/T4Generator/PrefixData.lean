module

public import Erdos361.Certificates.T4Generator.PrefixRuns1
public import Erdos361.Certificates.T4Generator.PrefixRuns2
public import Erdos361.Certificates.T4Generator.PrefixRuns3
public import Erdos361.Certificates.T4Generator.PrefixRuns4

/-! # The prefix rows of the ledger runs

The four parts of `prefixOK` on the ledger runs, joined. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- A check on a list holds once it holds on the first `n` entries and on the rest. -/
theorem all_of_take_drop {α : Type} {f : α → Bool} {l : List α} (n : ℕ)
    (h₁ : (l.take n).all f = true) (h₂ : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h₁, h₂, Bool.and_self]

/-- **The ledger prefix rows.** Every prefix base row of the ledger runs passes. -/
theorem ledgerRuns_prefixOK : ledgerRuns.all prefixOK = true :=
  all_of_take_drop 17 prefixRuns1 (all_of_take_drop 17 prefixRuns2
    (all_of_take_drop 17 prefixRuns3 prefixRuns4))

end Erdos361.Certificates.T4Generator
