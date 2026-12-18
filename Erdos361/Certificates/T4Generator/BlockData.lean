module

public import Erdos361.Certificates.T4Generator.Ledgers
public import Erdos361.Certificates.T4Generator.Block
public import Erdos361.Certificates.T4Generator.HighRateOrders5x1
public import Erdos361.Certificates.T4Generator.HighRateOrders5x2
public import Erdos361.Certificates.T4Generator.HighRateOrders6x1
public import Erdos361.Certificates.T4Generator.HighRateOrders6x2
public import Erdos361.Certificates.T4Generator.HighRateOrders6x3
public import Erdos361.Certificates.T4Generator.HighRateOrders6x4
public import Erdos361.Certificates.T4Generator.HighRate5x1
public import Erdos361.Certificates.T4Generator.HighRate5x2
public import Erdos361.Certificates.T4Generator.HighRate5x3
public import Erdos361.Certificates.T4Generator.HighRate5x4
public import Erdos361.Certificates.T4Generator.HighRate5x5
public import Erdos361.Certificates.T4Generator.HighRate5x6
public import Erdos361.Certificates.T4Generator.HighRate6x1
public import Erdos361.Certificates.T4Generator.HighRate6x2
public import Erdos361.Certificates.T4Generator.HighRate6x3
public import Erdos361.Certificates.T4Generator.HighRate6x4
public import Erdos361.Certificates.T4Generator.HighRate6x5
public import Erdos361.Certificates.T4Generator.Quarter1
public import Erdos361.Certificates.T4Generator.Quarter2
public import Erdos361.Certificates.T4Generator.Quarter3
public import Erdos361.Certificates.T4Generator.Quarter4
public import Erdos361.Certificates.T4Generator.Quarter5
public import Erdos361.Certificates.T4Generator.Quarter6
public import Erdos361.Certificates.T4Generator.Quarter7
public import Erdos361.Certificates.T4Generator.Quarter8
public import Erdos361.Certificates.T4Generator.Quarter9
public import Erdos361.Certificates.T4Generator.Quarter10
public import Erdos361.Certificates.T4Generator.Quarter11
public import Erdos361.Certificates.T4Generator.Quarter12
public import Erdos361.Certificates.T4Generator.Quarter13
public import Erdos361.Certificates.T4Generator.Quarter14
public import Erdos361.Certificates.T4Generator.Quarter15
public import Erdos361.Certificates.T4Generator.Quarter16
public import Erdos361.Certificates.T4Generator.Quarter17
public import Erdos361.Certificates.T4Generator.Quarter18

/-! # The block rows of the row 19 ledger runs

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- All quarter entries. -/
def quarterEntries : List TopEntry :=
  quarterEntries1 ++ quarterEntries2 ++ quarterEntries3 ++ quarterEntries4 ++ quarterEntries5 ++ quarterEntries6 ++ quarterEntries7 ++ quarterEntries8 ++ quarterEntries9 ++ quarterEntries10 ++ quarterEntries11 ++ quarterEntries12 ++ quarterEntries13 ++ quarterEntries14 ++ quarterEntries15 ++ quarterEntries16 ++ quarterEntries17 ++ quarterEntries18

/-- Every quarter entry passes. -/
theorem quarterEntries_ok : quarterEntries.all topEntryOK = true := by
  simp only [quarterEntries, List.all_append, quarterEntries1_ok, quarterEntries2_ok, quarterEntries3_ok, quarterEntries4_ok, quarterEntries5_ok, quarterEntries6_ok, quarterEntries7_ok, quarterEntries8_ok, quarterEntries9_ok, quarterEntries10_ok, quarterEntries11_ok, quarterEntries12_ok, quarterEntries13_ok, quarterEntries14_ok, quarterEntries15_ok, quarterEntries16_ok, quarterEntries17_ok, quarterEntries18_ok,
    Bool.and_self]

/-- Every order and target class at `5` copies passes. -/
theorem highCases5_ok : highOrdersOK 5 2 9 highCases5 = true := by
  have hall : (List.range' 0 28).all (highOrderOK 5 2 9 highCases5) = true :=
    all_range'_append (m := 22) (n := 6) highOrders5_1 highOrders5_2
  rw [highOrdersOK, show highOrderBound 5 2 9 + 1 = 28 from rfl,
    List.range_eq_range', hall]
  rfl

/-- Every order and target class at `6` copies passes. -/
theorem highCases6_ok : highOrdersOK 6 2 11 highCases6 = true := by
  have o27 : highOrderOK 6 2 11 highCases6 27 = true :=
    highOrderOK_of_classes (all_range'_append (m := 14) (n := 13) highOrders6_2 highOrders6_3)
  have r28 : (List.range' 0 28).all (highOrderOK 6 2 11 highCases6) = true :=
    all_range'_append (m := 27) (n := 1) highOrders6_1 (all_range'_one o27)
  have hall : (List.range' 0 45).all (highOrderOK 6 2 11 highCases6) = true :=
    all_range'_append (m := 28) (n := 17) r28 highOrders6_4
  rw [highOrdersOK, show highOrderBound 6 2 11 + 1 = 45 from rfl,
    List.range_eq_range', hall]
  rfl

/-- All high-rate tuples at `5` copies. -/
def highTuples5 : List HighTuple :=
  highTuples5_1 ++ highTuples5_2 ++ highTuples5_3 ++ highTuples5_4 ++ highTuples5_5 ++ highTuples5_6

/-- Every high-rate tuple at `5` copies passes. -/
theorem highTuples5_ok :
    highTuples5.all (highTupleOK 2 9 highCases5) = true := by
  simp only [highTuples5, List.all_append, highTuples5_1_ok, highTuples5_2_ok, highTuples5_3_ok, highTuples5_4_ok, highTuples5_5_ok, highTuples5_6_ok,
    Bool.and_self]

/-- All high-rate tuples at `6` copies. -/
def highTuples6 : List HighTuple :=
  highTuples6_1 ++ highTuples6_2 ++ highTuples6_3 ++ highTuples6_4 ++ highTuples6_5

/-- Every high-rate tuple at `6` copies passes. -/
theorem highTuples6_ok :
    highTuples6.all (highTupleOK 2 11 highCases6) = true := by
  simp only [highTuples6, List.all_append, highTuples6_1_ok, highTuples6_2_ok, highTuples6_3_ok, highTuples6_4_ok, highTuples6_5_ok,
    Bool.and_self]

/-- **The ledger block rows.** Every block base row of the ledger runs is recognized. -/
theorem ledgerRuns_blockOK :
    ledgerRuns.all (blockOK quarterEntries highTuples5 highTuples6) = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
