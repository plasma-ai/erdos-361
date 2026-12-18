module

public import Erdos361.Certificates.T4Generator.Block

/-! # Prefix rows of the row 19 ledger runs

A prefix row `z_i + ⋯ + z_{n-1} ≤ ρ` caps the windows from index `i` on, which lie in the
prefix of the profile through `t = v - i a` at the cutoff `v` and scale `a ∈ [l, u]`. The prefix
bound takes, over a difference step `d` and a Lev parameter `j` of the prefix with
`d j ≤ 11`, the packing bound `(v - (i + 1) l)/(d j)` or, when `d ∣ 420`, a bound from Lev's
interval theorem; `d j ≥ 12` gives `(v - (i + 1) l)/12`.

The Lev bound is checked through linear rows in the top scale `M` of the prefix, the scale `a`
and the prefix mass `p`: the packing row `a + j d p ≤ M`, the cutoff row `M + i a ≤ v`, the
lower row `1 ≤ L_h` and the upper row `U_h ≤ 1`, where `L_h = h a + 2 j (M - a) - j (j + 1) d p`
and `U_h = h a + (h - 2 j)(M - a) + j (j + 1) d p` are the ends of the `h`-fold Lev interval.
Eliminating `M` between two rows and bounding the term in `a` at the ends of the cell bounds
`p`. Over the arities `h = d m ≥ 2 j`, either `1 ≤ L_h` at the first, or `U_h ≤ 1 ≤ L_{h + d}`
at consecutive ones; once `1 ≤ h l + ρ j d (h + 1 - j)`, the upper row with the packing row
gives `p ≤ ρ` for that arity and all later ones. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The signed integer `m - n`. -/
def sqDiff (m n : ℕ) : SQ := ⟨NQ.ofNat m, NQ.ofNat n⟩

/-- A linear row `α M + β a + γ p ≤ δ` in the top scale `M` of a prefix, the scale `a` and the
prefix mass `p`. -/
structure LevRow where
  /-- The coefficient of the top scale. -/
  α : SQ
  /-- The coefficient of the scale. -/
  β : SQ
  /-- The coefficient of the prefix mass. -/
  γ : SQ
  /-- The right side. -/
  δ : SQ

/-- The packing row `a + j d p ≤ M`. -/
def levPackRow (d j : ℕ) : LevRow := ⟨sqDiff 0 1, sqDiff 1 0, sqDiff (j * d) 0, sqDiff 0 0⟩

/-- The cutoff row `M + i a ≤ v`. -/
def levCutoffRow (v : NQ) (i : ℕ) : LevRow := ⟨sqDiff 1 0, sqDiff i 0, sqDiff 0 0, SQ.ofNQ v⟩

/-- The lower row `1 ≤ L_h`, as `-2 j M + (2 j - h) a + j (j + 1) d p ≤ -1`. -/
def levLowerRow (d j h : ℕ) : LevRow :=
  ⟨sqDiff 0 (2 * j), sqDiff (2 * j) h, sqDiff (j * (j + 1) * d) 0, sqDiff 0 1⟩

/-- The upper row `U_h ≤ 1`, as `(h - 2 j) M + 2 j a + j (j + 1) d p ≤ 1`. -/
def levUpperRow (d j h : ℕ) : LevRow :=
  ⟨sqDiff h (2 * j), sqDiff (2 * j) 0, sqDiff (j * (j + 1) * d) 0, sqDiff 1 0⟩

/-- Eliminating `M` from a row `x` with `α ≤ 0` and a row `y` with `α ≥ 0` gives
`F p ≤ D - B a`. The pair closes when `F > 0` and `D - B a ≤ ρ F` at both ends `a = l, u`. -/
def levPairOK (lo hi rhs : NQ) (x y : LevRow) : Bool :=
  let F := SQ.sub (SQ.mul y.α x.γ) (SQ.mul x.α y.γ)
  let B := SQ.sub (SQ.mul y.α x.β) (SQ.mul x.α y.β)
  let D := SQ.sub (SQ.mul y.α x.δ) (SQ.mul x.α y.δ)
  let RF := SQ.mul (SQ.ofNQ rhs) F
  SQ.le x.α (SQ.ofNat 0) && SQ.le (SQ.ofNat 0) y.α && SQ.lt (SQ.ofNat 0) F &&
    SQ.le D (SQ.add RF (SQ.mul B (SQ.ofNQ lo))) && SQ.le D (SQ.add RF (SQ.mul B (SQ.ofNQ hi)))

/-- The arities `d m, d (m + 1), …`: the upper row at `d m` closes with the packing row once
`1 ≤ d m l + ρ j d (d m + 1 - j)`; otherwise `U_{d m} ≤ 1 ≤ L_{d m + d}` closes by one of four
pairs, and the check moves to `m + 1`. -/
def levAritiesOK (cutoff lo hi rhs : NQ) (i d j : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, m =>
    NQ.le (NQ.ofNat 1) (NQ.add (NQ.nsmul (d * m) lo) (NQ.nsmul (j * d * (d * m + 1 - j)) rhs)) ||
      ((levPairOK lo hi rhs (levLowerRow d j (d * m + d)) (levCutoffRow cutoff i) ||
          levPairOK lo hi rhs (levPackRow d j) (levUpperRow d j (d * m)) ||
          levPairOK lo hi rhs (levLowerRow d j (d * m + d)) (levUpperRow d j (d * m)) ||
          levPairOK lo hi rhs (levUpperRow d j (d * m)) (levCutoffRow cutoff i)) &&
        levAritiesOK cutoff lo hi rhs i d j fuel (m + 1))

/-- The Lev bound `p ≤ ρ` at the step `d` and parameter `j`: at the first arity
`d ⌈2 j/d⌉`, `1 ≤ L` closes with the cutoff row, and the later arities pass `levAritiesOK`. -/
def levOK (cutoff lo hi rhs : NQ) (i d j : ℕ) : Bool :=
  levPairOK lo hi rhs (levLowerRow d j (d * ((2 * j + d - 1) / d))) (levCutoffRow cutoff i) &&
    levAritiesOK cutoff lo hi rhs i d j (lo.den / (lo.num * d) + 2) ((2 * j + d - 1) / d)

/-- A prefix row `z_i + ⋯ + z_{size-1} ≤ ρ` in a cell `[l, u]` of a run with cutoff `v`: the
span `s = v - (i + 1) l` has `s ≤ 12 ρ`, and every step and parameter with `d j ≤ 11` has
`s ≤ d j ρ` or, with `d ∣ 420`, passes `levOK`. -/
def prefixRowOK (cutoff lo hi : NQ) (size : ℕ) (b : BaseRow) : Bool :=
  match b.params with
  | [i] =>
    Nat.blt i size && blockCoeffOK size b.row i (size - i) &&
      NQ.le (NQ.tsub cutoff (NQ.nsmul (i + 1) lo)) (NQ.nsmul 12 b.row.rhs) &&
      (List.range' 1 11).all fun d => (List.range' 1 (11 / d)).all fun j =>
        NQ.le (NQ.tsub cutoff (NQ.nsmul (i + 1) lo)) (NQ.nsmul (d * j) b.row.rhs) ||
          (420 % d == 0 && levOK cutoff lo hi b.row.rhs i d j)
  | _ => false

/-- Every prefix base row of a run passes `prefixRowOK`. -/
def prefixOK (r : Run) : Bool :=
  r.cells.all fun c => c.base.all fun b =>
    !decide (b.family = .prefixCap) || prefixRowOK r.cutoff c.lo c.hi c.size b

end Erdos361.Certificates.T4Generator
