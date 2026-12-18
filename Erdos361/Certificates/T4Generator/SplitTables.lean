module

public import Erdos361.Certificates.T4Generator.Ledgers
public import Erdos361.Certificates.T4Generator.SplitTables1
public import Erdos361.Certificates.T4Generator.SplitTables2
public import Erdos361.Certificates.T4Generator.SplitTables3
public import Erdos361.Certificates.T4Generator.SplitTables4
public import Erdos361.Certificates.T4Generator.SplitTables5
public import Erdos361.Certificates.T4Generator.SplitTables6
public import Erdos361.Certificates.T4Generator.SplitTables7
public import Erdos361.Certificates.T4Generator.SplitTables8
public import Erdos361.Certificates.T4Generator.SplitTables9
public import Erdos361.Certificates.T4Generator.SplitTables10
public import Erdos361.Certificates.T4Generator.SplitTables11
public import Erdos361.Certificates.T4Generator.SplitTables12
public import Erdos361.Certificates.T4Generator.SplitTables13
public import Erdos361.Certificates.T4Generator.SplitTables14
public import Erdos361.Certificates.T4Generator.SplitTables15
public import Erdos361.Certificates.T4Generator.SplitTables16

/-! # The rank tables of the word splits

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- All rank tables of the pair splits. -/
def pairTables : List PairTable :=
  pairTables1 ++ pairTables2 ++ pairTables3 ++ pairTables4 ++ pairTables5 ++ pairTables6 ++ pairTables7 ++ pairTables8 ++ pairTables9 ++ pairTables10 ++ pairTables11 ++ pairTables12 ++ pairTables13 ++ pairTables14 ++ pairTables15 ++ pairTables16

/-- Every rank table passes. -/
theorem pairTables_ok : pairTables.all pairTableOK = true := by
  simp only [pairTables, List.all_append, pairTables1_ok, pairTables2_ok, pairTables3_ok, pairTables4_ok, pairTables5_ok, pairTables6_ok, pairTables7_ok, pairTables8_ok, pairTables9_ok, pairTables10_ok, pairTables11_ok, pairTables12_ok, pairTables13_ok, pairTables14_ok, pairTables15_ok, pairTables16_ok,
    Bool.and_self]

/-- The rank tables of the three-input splits. -/
def tripleTables : List TripleTable := [
  ⟨1, 0, 3, 4, 2, 2, 4, 2, 3, 1,
    [(⟨31, 62⟩, ⟨1, 62⟩, ⟨1, 62⟩), (⟨30, 60⟩, ⟨1, 60⟩, ⟨1, 60⟩), (⟨29, 58⟩, ⟨1, 58⟩, ⟨1, 58⟩), (⟨28, 56⟩, ⟨1, 56⟩, ⟨1, 56⟩), (⟨27, 54⟩, ⟨1, 54⟩, ⟨1, 54⟩), (⟨26, 52⟩, ⟨1, 52⟩, ⟨1, 52⟩), (⟨25, 50⟩, ⟨1, 50⟩, ⟨1, 50⟩), (⟨24, 48⟩, ⟨1, 48⟩, ⟨1, 48⟩), (⟨23, 46⟩, ⟨1, 46⟩, ⟨1, 46⟩), (⟨22, 44⟩, ⟨1, 44⟩, ⟨1, 44⟩), (⟨21, 42⟩, ⟨1, 42⟩, ⟨1, 42⟩), (⟨20, 40⟩, ⟨1, 40⟩, ⟨1, 40⟩), (⟨19, 38⟩, ⟨1, 38⟩, ⟨1, 38⟩), (⟨18, 36⟩, ⟨1, 36⟩, ⟨1, 36⟩), (⟨16, 32⟩, ⟨1, 32⟩, ⟨1, 32⟩), (⟨15, 30⟩, ⟨1, 30⟩, ⟨1, 30⟩), (⟨14, 28⟩, ⟨1, 28⟩, ⟨1, 28⟩), (⟨13, 26⟩, ⟨1, 26⟩, ⟨1, 26⟩), (⟨12, 24⟩, ⟨1, 24⟩, ⟨1, 24⟩), (⟨11, 22⟩, ⟨1, 22⟩, ⟨1, 22⟩), (⟨9, 18⟩, ⟨1, 18⟩, ⟨1, 18⟩), (⟨8, 16⟩, ⟨1, 16⟩, ⟨1, 16⟩), (⟨6, 12⟩, ⟨1, 12⟩, ⟨1, 12⟩), (⟨5, 10⟩, ⟨1, 10⟩, ⟨1, 10⟩), (⟨4, 8⟩, ⟨1, 8⟩, ⟨1, 8⟩), (⟨7, 16⟩, ⟨2, 16⟩, ⟨1, 16⟩), (⟨2, 4⟩, ⟨3, 24⟩, ⟨1, 24⟩), (⟨13, 32⟩, ⟨4, 32⟩, ⟨1, 32⟩), (⟨9, 22⟩, ⟨3, 22⟩, ⟨1, 22⟩), (⟨5, 12⟩, ⟨2, 12⟩, ⟨1, 12⟩), (⟨3, 7⟩, ⟨1, 7⟩, ⟨1, 7⟩), (⟨7, 18⟩, ⟨3, 18⟩, ⟨1, 18⟩), (⟨4, 10⟩, ⟨2, 10⟩, ⟨1, 10⟩), (⟨1, 2⟩, ⟨5, 26⟩, ⟨1, 26⟩), (⟨14, 42⟩, ⟨8, 42⟩, ⟨1, 42⟩), (⟨12, 36⟩, ⟨7, 36⟩, ⟨1, 36⟩), (⟨10, 30⟩, ⟨6, 30⟩, ⟨1, 30⟩), (⟨8, 24⟩, ⟨1, 4⟩, ⟨1, 24⟩), (⟨6, 18⟩, ⟨4, 18⟩, ⟨1, 18⟩), (⟨5, 15⟩, ⟨3, 15⟩, ⟨1, 15⟩), (⟨4, 12⟩, ⟨3, 12⟩, ⟨1, 12⟩), (⟨5, 16⟩, ⟨4, 16⟩, ⟨1, 16⟩), (⟨7, 24⟩, ⟨6, 24⟩, ⟨1, 24⟩), (⟨8, 28⟩, ⟨7, 28⟩, ⟨1, 28⟩), (⟨3, 10⟩, ⟨3, 10⟩, ⟨1, 10⟩), (⟨5, 18⟩, ⟨3, 18⟩, ⟨2, 18⟩), (⟨4, 16⟩, ⟨3, 16⟩, ⟨2, 16⟩), (⟨5, 22⟩, ⟨3, 22⟩, ⟨3, 22⟩), (⟨4, 18⟩, ⟨4, 18⟩, ⟨2, 18⟩), (⟨1, 4⟩, ⟨4, 24⟩, ⟨3, 24⟩), (⟨3, 15⟩, ⟨3, 15⟩, ⟨1, 7⟩), (⟨2, 10⟩, ⟨3, 21⟩, ⟨3, 21⟩), (⟨4, 22⟩, ⟨4, 22⟩, ⟨3, 22⟩), (⟨5, 28⟩, ⟨4, 28⟩, ⟨4, 28⟩), (⟨3, 18⟩, ⟨3, 18⟩, ⟨3, 18⟩)]⟩]

/-- Every three-input rank table passes. -/
theorem tripleTables_ok : tripleTables.all tripleTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
