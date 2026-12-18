module

public import Erdos361.Certificates.LevBranches.Rows

/-! # The checker of the translated Lev alternatives

Each alternative's rows, with the excess, the region and `p ≥ 0`, are refuted by elimination.
The rows are generated from `(d, k, h)`, so a certificate stores no data. -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- Every alternative at difference step `d` and Lev parameter `k` is refuted: the first
compatible arity, and each bracket between successive compatible arities through `hmax`. -/
def Box.familyOK (B : Box) (d k : ℕ) : Bool :=
  if B.dropEight && d == 8 && k == 1 then true
  else if B.divisor % d = 0 then
    infeasible ([levLower d k (B.first d k)] ++ B.packRows d k ++ B.base) &&
      (List.range' (B.first d k) (B.hmax + 1 - B.first d k)).all fun h =>
        h % B.stride d != 0 ||
          infeasible ([levUpper d k h, levLower d k (h + B.stride d)] ++ B.packRows d k ++ B.base)
  else infeasible ([B.wideRow (k * d)] ++ B.base)

/-- Every alternative at difference step `d` is refuted. -/
def Box.stepOK (B : Box) (d : ℕ) : Bool :=
  (List.range' 1 (15 / d)).all (B.familyOK d)

/-- The alternatives without a step are refuted. -/
def Box.extraOK (B : Box) : Bool :=
  infeasible ([zeroRow] ++ B.base) && infeasible ([B.wideRow 16] ++ B.base)

end Erdos361.Certificates.LevBranches
