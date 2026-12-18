module

public import Erdos361.Certificates.Row6PairCap.Checker

/-! # Order-thirteen receiver tables of a class

A table of the class `(lo, C)` lists blocks of branches, one block per half support. It passes
when its blocks cover every half support, each block covers every positive support of its half
support, and every branch passes the receiver bound of the class. -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Cert6C (Branch blockOK domainOK)

/-- A branch passes the order-thirteen receiver bound of the class `(lo, C)`. -/
def branchOK (lo C : NQ) (b : Branch) : Bool := receiverOK 13 b.1 b.2.1 lo C b.2.2

/-- A checked order-thirteen table of the class `(lo, C)`. -/
def tableOK (lo C : NQ) (table : List (List Branch)) : Bool :=
  domainOK 13 table && table.all (blockOK 13) && table.all (fun block => block.all (branchOK lo C))

end Erdos361.Certificates.Row6PairCap
