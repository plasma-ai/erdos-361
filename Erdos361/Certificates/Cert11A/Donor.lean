module

public import Erdos361.Certificates.Cert11A.Phase

/-!
# The labeled path of a donor

The labeled paths at the join use a donor of type `(d, 1)` with mass above `c`. Labels are residues
modulo `d` scaled so that `x_n` has label `e`; the donor's elements are congruent to `x_n`, so
its top `β_n` has label `e` too. Members below `q = (1 - 4a)/3` are donor elements, which
gives the donor gap `(b₁, (1 - 4a₁)/3)` of label `e` and `(a₀, (1 - 4a₁)/3)` of the other
labels. The word `h D_n + k z_n` with `h e + k χ ≡ 0 (mod d)` lies on the class of `n` and
does not straddle it, which gives the holes `((1 - U_h)/k, (1 - L_h)/k)` for `2 ≤ h ≤ 8` and
`1 ≤ k ≤ 8`, with `L_h = (h - 2) a₁ + 2 b₁ - 2 d c` and `U_h = 2 a₀ + (h - 2) b₀ + 2 d c`.
-/

@[expose] public section

namespace Erdos361.Certificates.Cert11A

open Wedge

/-- `L_h = (h - 2) a₁ + 2 b₁ - 2 d c`, above the left end `A_h` of the word `h D_n`. -/
def donorLower (d : ℕ) (c : ℚ) (B : Box) (h : ℕ) : ℚ :=
  ((h : ℚ) - 2) * B.a1 + 2 * B.b1 - 2 * d * c

/-- `U_h = 2 a₀ + (h - 2) b₀ + 2 d c`, below the right end `Z_h` of the word `h D_n`. -/
def donorUpper (d : ℕ) (c : ℚ) (B : Box) (h : ℕ) : ℚ :=
  2 * B.a0 + ((h : ℚ) - 2) * B.b0 + 2 * d * c

/-- The holes of label `χ`: code `0` is the donor gap, and code `1 + 8 (h - 2) + (k - 1)` the
hole `((1 - U_h)/k, (1 - L_h)/k)` when `h e + k χ ≡ 0 (mod d)`. -/
def donorHole (d e : ℕ) (c : ℚ) (B : Box) (χ code : ℕ) : Option (ℚ × ℚ) :=
  if code = 0 then some (if χ = e then B.b1 else B.a0, (1 - 4 * B.a1) / 3)
  else if code ≤ 56 ∧ ((2 + (code - 1) / 8) * e + (1 + (code - 1) % 8) * χ) % d = 0 then
    some ((1 - donorUpper d c B (2 + (code - 1) / 8)) / ((1 + (code - 1) % 8 : ℕ) : ℚ),
      (1 - donorLower d c B (2 + (code - 1) / 8)) / ((1 + (code - 1) % 8 : ℕ) : ℚ))
  else none

/-- The labeled path of `N` vertices for a donor of type `(d, 1)` with mass above `c` at the
cutoff `σ`: labels modulo `d`, with `x_n` and `β_n` of label `e`. -/
def donorPath (d N e : ℕ) (σ c : ℚ) : Path := ⟨d, N, e, e, σ, donorHole d e c⟩

end Erdos361.Certificates.Cert11A
