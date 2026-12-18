module

public import Erdos361.Certificates.Row6O1.Interval0
public import Erdos361.Certificates.Row6O1.Interval1
public import Erdos361.Certificates.Row6O1.Interval2
public import Erdos361.Certificates.Row6O1.Interval3
public import Erdos361.Certificates.Row6O1.Wide
public import Erdos361.Certificates.Row6Mid.Tilings

/-! # Strict O1 certificate checks at the final switch -/

@[expose] public section

namespace Erdos361.Certificates.Row6O1

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def casesO1 := [wide_0, wide_1, wide_2, wide_3, wide_4, wide_5, wide_6,
  small_0, small_1, small_2, small_3, eight_0, eight_1, eight_2, eight_3] ++
  levs_0 ++ levs_1 ++ levs_2 ++ levs_3

def parityMargin (c : Case) : Bool :=
  let r := comb c.lam (c.kind.cons c.lo c.hi c.p0)
  SQ.lt r.c₀ c.target.c₀ ||
    ((c.kind.type == some (2, 1, 1, 10) || c.kind.type == some (2, 2, 1, 10)) &&
      eqv r.c₀ sT && eqv r.ca (SQ.negate (Cert8A.frac 5 4)) &&
      eqv r.cp neg1 && eqv r.cw (SQ.ofNat 0))

theorem parityMargins : casesO1.all parityMargin = true := by
  decide +kernel

end Erdos361.Certificates.Row6O1
