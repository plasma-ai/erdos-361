module

public import Erdos361.Certificates.Row6PairCap.ReceiverS0
public import Erdos361.Certificates.Row6PairCap.ReceiverS1
public import Erdos361.Certificates.Row6PairCap.ReceiverS2
public import Erdos361.Certificates.Row6PairCap.ReceiverS3
public import Erdos361.Certificates.Row6PairCap.ReceiverS4
public import Erdos361.Certificates.Row6PairCap.ReceiverS5
public import Erdos361.Certificates.Row6PairCap.ReceiverS6
public import Erdos361.Certificates.Row6PairCap.ReceiverS7
public import Erdos361.Certificates.Row6PairCap.ReceiverS8
public import Erdos361.Certificates.Row6PairCap.ReceiverS9
public import Erdos361.Certificates.Row6PairCap.ReceiverS10
public import Erdos361.Certificates.Row6PairCap.ReceiverS11
public import Erdos361.Certificates.Row6PairCap.ReceiverS12
public import Erdos361.Certificates.Row6PairCap.ReceiverS13
public import Erdos361.Certificates.Row6PairCap.ReceiverS14
public import Erdos361.Certificates.Row6PairCap.RanksS0
public import Erdos361.Certificates.Row6PairCap.RanksS1
public import Erdos361.Certificates.Row6PairCap.RanksS2
public import Erdos361.Certificates.Row6PairCap.RanksS3
public import Erdos361.Certificates.Row6PairCap.RanksS4
public import Erdos361.Certificates.Row6PairCap.RanksS5
public import Erdos361.Certificates.Row6PairCap.RanksS6
public import Erdos361.Certificates.Row6PairCap.RanksS7
public import Erdos361.Certificates.Row6PairCap.RanksS8
public import Erdos361.Certificates.Row6PairCap.RanksS9
public import Erdos361.Certificates.Row6PairCap.RanksS10
public import Erdos361.Certificates.Row6PairCap.RanksS11
public import Erdos361.Certificates.Row6PairCap.RanksS12
public import Erdos361.Certificates.Row6PairCap.RanksS13
public import Erdos361.Certificates.Row6PairCap.RanksS14
public import Erdos361.Certificates.Row6PairCap.Classes

/-! # Row 6 tables of the small-scale classes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch)

/-- Each small-scale class and its order-thirteen receiver table. -/
def smallTables : List ((NQ × NQ) × List (List Branch)) := [
  ((⟨1, 199⟩, ⟨711, 1599⟩), receiverS0),
  ((⟨80, 11906⟩, ⟨713, 1599⟩), receiverS1),
  ((⟨5, 566⟩, ⟨179, 399⟩), receiverS2),
  ((⟨1, 99⟩, ⟨717, 1599⟩), receiverS3),
  ((⟨11671, 962999⟩, ⟨9, 19⟩), receiverS4),
  ((⟨5, 377⟩, ⟨1443, 3199⟩), receiverS5),
  ((⟨3, 199⟩, ⟨723, 1599⟩), receiverS6),
  ((⟨7, 399⟩, ⟨727, 1599⟩), receiverS7),
  ((⟨1, 49⟩, ⟨73, 159⟩), receiverS8),
  ((⟨9, 399⟩, ⟨733, 1599⟩), receiverS9),
  ((⟨1, 39⟩, ⟨23, 49⟩), receiverS10),
  ((⟨11, 399⟩, ⟨369, 799⟩), receiverS11),
  ((⟨3, 99⟩, ⟨739, 1599⟩), receiverS12),
  ((⟨13, 399⟩, ⟨741, 1599⟩), receiverS13),
  ((⟨7, 199⟩, ⟨371, 799⟩), receiverS14)]

/-- The tables are those of the small-scale classes, in order. -/
theorem smallTables_classes : smallTables.map Prod.fst = smallClasses := rfl

/-- Every table passes at its class. -/
theorem smallTables_ok : smallTables.all (fun p => tableOK p.1.1 p.1.2 p.2) = true := by
  simp only [smallTables, List.all_cons, List.all_nil, Bool.and_true,
    receiverS0_table, receiverS1_table, receiverS2_table, receiverS3_table, receiverS4_table,
    receiverS5_table, receiverS6_table, receiverS7_table, receiverS8_table, receiverS9_table,
    receiverS10_table, receiverS11_table, receiverS12_table, receiverS13_table,
    receiverS14_table]

/-- The rank tables pass at every small-scale class. -/
theorem smallRanks_ok : smallClasses.all (fun lC => indices.all (indexOK lC.1 lC.2) &&
    bandsOK lC.1 lC.2 (NQ.ofNat 0) (NQ.ofNat 0) rankBands) = true := by
  simp only [smallClasses, List.all_cons, List.all_nil, Bool.and_true,
    indicesS0_ok, rankBandsS0_ok, indicesS1_ok, rankBandsS1_ok, indicesS2_ok, rankBandsS2_ok,
    indicesS3_ok, rankBandsS3_ok, indicesS4_ok, rankBandsS4_ok, indicesS5_ok, rankBandsS5_ok,
    indicesS6_ok, rankBandsS6_ok, indicesS7_ok, rankBandsS7_ok, indicesS8_ok, rankBandsS8_ok,
    indicesS9_ok, rankBandsS9_ok, indicesS10_ok, rankBandsS10_ok, indicesS11_ok,
    rankBandsS11_ok, indicesS12_ok, rankBandsS12_ok, indicesS13_ok, rankBandsS13_ok,
    indicesS14_ok, rankBandsS14_ok]

end Erdos361.Certificates.Row6PairCap
