module

public import Erdos361.Certificates.Cert11A.Checker
public import Erdos361.Certificates.Wedge.Checker

/-!
# The parity path of the donor type `(2, 2)` on the wedge

The high-mass case at the join `σ = 59/140` has target `1/10` on the wedge
`7/60 ≤ a ≤ 23/196`. A donor of type `(d, 2)` with mass above `c` has the words `h D_n`
for `h ≥ 4`, whose left ends are at most
`L_h = (h - 4) a₁ + 4 b₁ - 6 d c` and right ends at least
`U_h = 4 a₀ + (h - 4) b₀ + 6 d c` on a box `[a₀, a₁] × [b₀, b₁]` of `(a, β)`. Labels are
residues modulo `d` scaled so that `x_n` has label `e`. Members below `q = (1 - 4a)/3` are
donor elements, which gives the donor gap `(b₁, (1 - 4a₁)/3)` of label `e` and
`(a₀, (1 - 4a₁)/3)` of the other labels, and the word `h D_n + k z_n` with
`h e + k χ ≡ 0 (mod d)` does not straddle `n`, which gives the holes
`((1 - U_h)/k, (1 - L_h)/k)` for `4 ≤ h ≤ 8` and `1 ≤ k ≤ 8`.

For the type `(2, 2)` with odd `x_n` the mass is above `p_*(23/196) = 1213/88200`, where
`p_*(a) = 3/200 - (a - 1/9)/5`, and `a + 4 p_* ≤ β ≤ (1 - 4a)/3`. The eight vertices of the
path are the start `n/2 + r` and its reflections across the donor's top, as in the parity path
at the join, with labels the parities. One box covers the wedge.
-/

@[expose] public section

namespace Erdos361.Certificates.A4WedgeParity

open Wedge Cert11A

/-- `L_h = (h - 4) a₁ + 4 b₁ - 6 d c`, above the left end `A_h` of the word `h D_n` of a
donor of type `(d, 2)`. -/
def twoLower (d : ℕ) (c : ℚ) (B : Box) (h : ℕ) : ℚ :=
  ((h : ℚ) - 4) * B.a1 + 4 * B.b1 - 6 * d * c

/-- `U_h = 4 a₀ + (h - 4) b₀ + 6 d c`, below the right end `Z_h` of the word `h D_n` of a
donor of type `(d, 2)`. -/
def twoUpper (d : ℕ) (c : ℚ) (B : Box) (h : ℕ) : ℚ :=
  4 * B.a0 + ((h : ℚ) - 4) * B.b0 + 6 * d * c

/-- The holes of label `χ` for a donor of type `(d, 2)`: code `0` is the donor gap, and code
`1 + 8 (h - 2) + (k - 1)` for `4 ≤ h ≤ 8` the hole `((1 - U_h)/k, (1 - L_h)/k)` when
`h e + k χ ≡ 0 (mod d)`. -/
def twoHole (d e : ℕ) (c : ℚ) (B : Box) (χ code : ℕ) : Option (ℚ × ℚ) :=
  if code = 0 then some (if χ = e then B.b1 else B.a0, (1 - 4 * B.a1) / 3)
  else if 17 ≤ code ∧ code ≤ 56 ∧
      ((2 + (code - 1) / 8) * e + (1 + (code - 1) % 8) * χ) % d = 0 then
    some ((1 - twoUpper d c B (2 + (code - 1) / 8)) / ((1 + (code - 1) % 8 : ℕ) : ℚ),
      (1 - twoLower d c B (2 + (code - 1) / 8)) / ((1 + (code - 1) % 8 : ℕ) : ℚ))
  else none

/-- The labeled path of `N` vertices for a donor of type `(d, 2)` with mass above `c` at the
cutoff `σ`: labels modulo `d`, with `x_n` and `β_n` of label `e`. -/
def twoPath (d N e : ℕ) (σ c : ℚ) : Path := ⟨d, N, e, e, σ, twoHole d e c⟩

/-- The mass bound `p_*(23/196) = 1213/88200`. -/
def parityMass : ℚ := 1213 / 88200

/-- The parity path of the type `(2, 2)` with odd `x_n`: eight vertices, labels modulo `2`. -/
def parity : Path := twoPath 2 8 1 cutoff parityMass

/-- The box `[7/60, 23/196] × [7/60 + 4 p_*, 8/45]`, with `8/45 = (1 - 4 · 7/60)/3`. -/
def box : Box := ⟨7 / 60, 23 / 196, 7 / 60 + 4 * parityMass, 8 / 45⟩

/-- The test of the box: the certificate with the host walks, windows and cuts passes. -/
def leafOK (hosts : List (List Item)) (windows : List (ℤ × ℤ)) (cuts : List (List ℚ)) : Bool :=
  parity.certOK ⟨box, hosts, windows, cuts⟩ (1 / 10)

end Erdos361.Certificates.A4WedgeParity
