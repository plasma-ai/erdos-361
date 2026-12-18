module

public import Erdos361.Certificates.T4Generator.Ledgers
public import Erdos361.Certificates.T4Generator.EarlyTop1
public import Erdos361.Certificates.T4Generator.EarlyTop2
public import Erdos361.Certificates.T4Generator.EarlyTop3
public import Erdos361.Certificates.T4Generator.EarlyTop4
public import Erdos361.Certificates.T4Generator.EarlyTop5
public import Erdos361.Certificates.T4Generator.EarlyTop6
public import Erdos361.Certificates.T4Generator.EarlyTop7
public import Erdos361.Certificates.T4Generator.EarlyTop8
public import Erdos361.Certificates.T4Generator.EarlyTop9

/-! # The early-top entries of the row 19 ledger runs

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- All early-top entries. -/
def earlyTopEntries : List TopEntry :=
  earlyTopEntries1 ++ earlyTopEntries2 ++ earlyTopEntries3 ++ earlyTopEntries4 ++ earlyTopEntries5 ++ earlyTopEntries6 ++ earlyTopEntries7 ++ earlyTopEntries8 ++ earlyTopEntries9

/-- Every early-top entry passes. -/
theorem earlyTopEntries_ok : earlyTopEntries.all topEntryOK = true := by
  simp only [earlyTopEntries, List.all_append, earlyTopEntries1_ok, earlyTopEntries2_ok, earlyTopEntries3_ok, earlyTopEntries4_ok, earlyTopEntries5_ok, earlyTopEntries6_ok, earlyTopEntries7_ok, earlyTopEntries8_ok, earlyTopEntries9_ok,
    Bool.and_self]

/-- **The ledger early-top rows.** Every early-top base row of the ledger runs has an entry. -/
theorem ledgerRuns_earlyTopOK : ledgerRuns.all (earlyTopOK earlyTopEntries) = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
