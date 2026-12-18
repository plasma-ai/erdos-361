module

public import Erdos361.Certificates.Cert11A.Checker
public import Erdos361.Certificates.Cert11A.Donor
public import Erdos361.Certificates.Wedge.Checker

/-!
# The parity path at the join

The donor type `(2, 1)` at the join `σ = 59/140` with target `1/10` uses eight
alternating residue classes labeled by parity for `117/980 ≤ a ≤ 17/140`.
The donor's mass is above `p_* = c₀ + (σ - t(17/140))/2 = 13/840`,
where `t(a) = (1 + 2a)/3`, and `1/6 ≤ β ≤ 128/735`. The path is the donor path
`donorPath 2 8 e` with mass above `p_*`, where `e` is the parity of `x_n`: the start `n/2 + r`
and its reflections across the donor's top give eight vertices, and on a box the host of
parity `χ` loses the holes of the words `h D_n + k z_n` with `h e + k χ` even and the donor
gap. One box covers the range for both parities.
-/

@[expose] public section

namespace Erdos361.Certificates.Parity59

open Wedge Cert11A

/-- The mass bound `p_* = c₀ + (σ - t(17/140))/2 = 13/840`. -/
def parityMass : ℚ := 13 / 840

/-- The parity path for `x_n` of parity `e`: eight vertices, labels modulo `2`. -/
def parity (e : ℕ) : Path := donorPath 2 8 e cutoff parityMass

/-- The box `[117/980, 17/140] × [1/6, 128/735]`. -/
def box : Box := ⟨117 / 980, 17 / 140, 1 / 6, 128 / 735⟩

/-- The test of the box for `x_n` of parity `e`: the certificate with the host walks, windows
and cuts passes. -/
def leafOK (e : ℕ) (hosts : List (List Item)) (windows : List (ℤ × ℤ))
    (cuts : List (List ℚ)) : Bool :=
  (parity e).certOK ⟨box, hosts, windows, cuts⟩ (1 / 10)

end Erdos361.Certificates.Parity59
