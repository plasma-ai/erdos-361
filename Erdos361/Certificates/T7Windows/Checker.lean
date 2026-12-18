module

public import Erdos361.Certificates.Kernel

/-!
# Kernel checker for the window-LP cells at 23/60

A cell bounds `P(23/60)` by `1/12` on a closed interval `[lo, hi]` of least scales `a`, by the
window linear program. The prefix below the offset
`τ(a) = t0 + t1 a` is cut into the windows `r_i = Z_a(h_i)` at the heights `h_i(a) = τ(a) - i a`
for `0 ≤ i ≤ M` and the residual prefix `R = P(h_{M+1})`; the shell `q` lies above the offset
and `rs = Z_a(23/60)` is the window at the cutoff. The variables are numbered `0` for `q`, `1`
for `rs`, `2` for `R` and `i + 3` for `r_i`. A row has the variables with coefficient `1` and
those with coefficient `-1`, each as a list of intervals of consecutive variables, gates that
are affine in `a`, and a right side that is convex in `a`, given here at the ends of the cell.

`cellOK` tests that every gate holds at both ends, that the weighted coefficients put load at
least one on `q`, `R` and every window and at least zero on `rs`, and that the weighted right
sides are at most `1/12` at both ends. `chainOK` tests that a list of cells chains from one
scale to another. The Lev prefix is evaluated exactly: the index `k = ⌊C/t⌋` of each Lev bound
is computed and checked.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Windows

/-- The cap class of a pair row. -/
inductive Cap where
  /-- The truncated half cap of the certified cell of index `j`. -/
  | trunc (j : ℕ)
  /-- The half-word cap `7/13` at the least scale. -/
  | full7

/-- One row of a cell. -/
inductive Row where
  /-- `q ≤ (23/60 - τ)₊`. -/
  | shell
  /-- `r_i ≤ (h_i - a)₊`. -/
  | pos (i : ℕ)
  /-- `r_k + ⋯ + r_M + R ≤ (h_k - a)₊`. -/
  | posP (k : ℕ)
  /-- `r_k + ⋯ + r_M + R ≤ P_Lev(h_k)`. -/
  | lev (k : ℕ)
  /-- `r_p ≤ r_{p-1}`. -/
  | mono (p : ℕ)
  /-- `r_0 ≤ rs` when `τ ≤ 23/60`. -/
  | monoTop
  /-- `r_i + r_j ≤` the cap of the class times `a`. -/
  | pair (i j : ℕ) (cap : Cap)
  /-- `r_i + rs ≤` the cap of the class times `a`. -/
  | pairTop (i : ℕ) (cap : Cap)
  /-- `∑_{l<k} (r_{p+l} + r_{q+l}) ≤ k a/2`, the cap at the period `k x_n` of the certified
  cell of index `j`. -/
  | blk (k p q j : ℕ)

/-- A closed cell of least scales with its window linear program and dual certificate. -/
structure Cell where
  /-- The left end. -/
  lo : NQ
  /-- The right end. -/
  hi : NQ
  /-- The constant term of the offset. -/
  t0 : NQ
  /-- The coefficient of the scale in the offset. -/
  t1 : NQ
  /-- The index of the last window. -/
  M : ℕ
  /-- The rows with positive multipliers. -/
  rows : List (Row × NQ)

namespace Kernel

/-- The cutoff `23/60`. -/
def cutoff : NQ := ⟨23, 59⟩

/-- The bound `1/12`. -/
def bound : NQ := ⟨1, 11⟩

/-- The certified cells `(C, l)` of the truncated cap. The cap with tail ceiling `C`
holds from the least scale `l`. -/
def capCell : ℕ → NQ × NQ
  | 0 => (⟨87, 199⟩, ⟨1, 999⟩)
  | 1 => (⟨7, 15⟩, ⟨1, 399⟩)
  | 2 => (⟨11, 24⟩, ⟨1, 199⟩)
  | 3 => (⟨179, 399⟩, ⟨1, 99⟩)
  | 4 => (⟨91, 199⟩, ⟨3, 199⟩)
  | 5 => (⟨23, 49⟩, ⟨1, 49⟩)
  | 6 => (⟨37, 79⟩, ⟨1, 39⟩)
  | _ => (⟨37, 79⟩, ⟨3, 79⟩)

/-- The offset `τ(a) = t0 + t1 a`. -/
def offset (c : Cell) (a : NQ) : NQ := NQ.add c.t0 (NQ.mul c.t1 a)

/-- `h_v(a) ≥ 0`. -/
def nonneg (c : Cell) (a : NQ) (v : ℕ) : Bool := NQ.le (NQ.nsmul v a) (offset c a)

/-- `h_v(a)`, truncated at zero. -/
def height (c : Cell) (a : NQ) (v : ℕ) : NQ := NQ.tsub (offset c a) (NQ.nsmul v a)

/-- The index `k = ⌊C/t⌋` of the Lev bound. -/
def levIndex (t C : NQ) : ℕ := NQ.floorNat (NQ.div C t)

/-- The index satisfies `k t ≤ C < (k+1) t`. -/
def levIndexOK (t C : NQ) : Bool :=
  NQ.le (NQ.nsmul (levIndex t C) t) C && NQ.lt C (NQ.nsmul (Nat.succ (levIndex t C)) t)

/-- The Lev bound `(2t - C/(k+1))/(k+2)`. -/
def levQ (t C : NQ) : NQ :=
  NQ.divNat (NQ.tsub (NQ.nsmul 2 t) (NQ.divNat C (Nat.succ (levIndex t C))))
    (Nat.add (levIndex t C) 2)

/-- Every Lev index of `P_Lev(t)` is checked. -/
def plevOK (t : NQ) : Bool :=
  levIndexOK t (NQ.ofNat 1) && levIndexOK t ⟨7, 19⟩ && levIndexOK t ⟨2, 14⟩

/-- `P_Lev(t) = max(L(t,1), t/16, L(t,7/20)/8, L(t,7/20)/9, L(t,2/15)/13)`. -/
def plevQ (t : NQ) : NQ :=
  NQ.max (NQ.max (levQ t (NQ.ofNat 1)) (NQ.divNat t 16))
    (NQ.max (NQ.divNat (levQ t ⟨7, 19⟩) 8)
      (NQ.max (NQ.divNat (levQ t ⟨7, 19⟩) 9) (NQ.divNat (levQ t ⟨2, 14⟩) 13)))

/-- The pair of heights `u + v` is within the class of a pair row at the scale `a`. -/
def capOK (lo a u v : NQ) : Cap → Bool
  | .trunc j =>
    Nat.blt j 8 && NQ.le (capCell j).2 lo &&
      NQ.le (NQ.add u v) (NQ.add (capCell j).1 (NQ.divNat (NQ.nsmul 3 a) 2))
  | .full7 => true

/-- The gates of a row at the end `a` of its cell. -/
def gateOK (c : Cell) (a : NQ) : Row → Bool
  | .shell => true
  | .pos _ => true
  | .posP k => Nat.ble k (Nat.succ c.M)
  | .lev k => Nat.ble k (Nat.succ c.M) && NQ.lt (NQ.nsmul k a) (offset c a) &&
      plevOK (height c a k)
  | .mono p => Nat.ble 1 p
  | .monoTop => NQ.le (offset c a) cutoff
  | .pair i j cap => nonneg c a i && nonneg c a j &&
      NQ.le (NQ.nsmul 2 (NQ.add (height c a i) (height c a j))) (NQ.add (NQ.ofNat 1) a) &&
      capOK c.lo a (height c a i) (height c a j) cap
  | .pairTop i cap => nonneg c a i &&
      NQ.le (NQ.nsmul 2 (NQ.add (height c a i) cutoff)) (NQ.add (NQ.ofNat 1) a) &&
      capOK c.lo a (height c a i) cutoff cap
  | .blk k p q j => Nat.ble 2 k && !Nat.beq (Nat.mod k 13) 0 && nonneg c a p && nonneg c a q &&
      NQ.le (NQ.nsmul 2 (NQ.add (height c a p) (height c a q)))
        (NQ.add (NQ.ofNat 1) (NQ.nsmul k a)) &&
      Nat.blt j 8 && NQ.le (capCell j).2 c.lo &&
      NQ.le (NQ.add (height c a p) (height c a q))
        (NQ.add (capCell j).1 (NQ.divNat (NQ.nsmul (Nat.mul 3 k) a) 2))

/-- The right side of a row at the end `a` of its cell. -/
def rhsQ (c : Cell) (a : NQ) : Row → NQ
  | .shell => NQ.tsub cutoff (offset c a)
  | .pos i => height c a (Nat.succ i)
  | .posP k => height c a (Nat.succ k)
  | .lev k => plevQ (height c a k)
  | .mono _ => NQ.ofNat 0
  | .monoTop => NQ.ofNat 0
  | .pair _ _ .full7 => NQ.divNat (NQ.nsmul 7 a) 13
  | .pair _ _ (.trunc _) => NQ.divNat a 2
  | .pairTop _ .full7 => NQ.divNat (NQ.nsmul 7 a) 13
  | .pairTop _ (.trunc _) => NQ.divNat a 2
  | .blk k _ _ _ => NQ.divNat (NQ.nsmul k a) 2

/-- The number of the intervals `[start, start + length)` of variables that contain `t`. -/
def hits (t : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | iv :: ivs => cond (Nat.ble iv.1 t && Nat.blt t (Nat.add iv.1 iv.2))
      (Nat.succ (hits t ivs)) (hits t ivs)

/-- The variables of a row with coefficient `1`, as intervals `(start, length)`. -/
def plus (c : Cell) : Row → List (ℕ × ℕ)
  | .shell => [(0, 1)]
  | .pos i => [(Nat.add i 3, 1)]
  | .posP k => [(2, 1), (Nat.add k 3, Nat.sub (Nat.succ c.M) k)]
  | .lev k => [(2, 1), (Nat.add k 3, Nat.sub (Nat.succ c.M) k)]
  | .mono p => [(Nat.add p 3, 1)]
  | .monoTop => [(3, 1)]
  | .pair i j _ => [(Nat.add i 3, 1), (Nat.add j 3, 1)]
  | .pairTop i _ => [(Nat.add i 3, 1), (1, 1)]
  | .blk k p q _ => [(Nat.add p 3, k), (Nat.add q 3, k)]

/-- The variables of a row with coefficient `-1`, as intervals. -/
def minus : Row → List (ℕ × ℕ)
  | .mono p => [(Nat.add p 2, 1)]
  | .monoTop => [(1, 1)]
  | _ => []

/-- The weighted number of intervals `f r` of the rows that contain the variable `t`. -/
def load (f : Row → List (ℕ × ℕ)) (t : ℕ) : List (Row × NQ) → NQ
  | [] => NQ.ofNat 0
  | r :: rs => NQ.add (NQ.nsmul (hits t (f r.1)) r.2) (load f t rs)

/-- The weighted right sides at the end `a`. -/
def value (c : Cell) (a : NQ) : List (Row × NQ) → NQ
  | [] => NQ.ofNat 0
  | r :: rs => NQ.add (NQ.mul r.2 (rhsQ c a r.1)) (value c a rs)

/-- `1` on `q`, `R` and the windows; `0` on `rs`. -/
def objective (t : ℕ) : NQ := cond (Nat.beq t 1) (NQ.ofNat 0) (NQ.ofNat 1)

/-- Every variable of the row is one of the `M + 4` variables of the cell. -/
def varsOK (c : Cell) (r : Row) : Bool :=
  (plus c r).all (fun iv => Nat.ble (Nat.add iv.1 iv.2) (Nat.add c.M 4)) &&
    (minus r).all (fun iv => Nat.ble (Nat.add iv.1 iv.2) (Nat.add c.M 4))

end Kernel

open Kernel

/-- The test of one cell: ordered ends, valid rows with gates at both ends, load at least the
objective on every variable, and weighted right sides at most `1/12` at both ends. -/
def cellOK (c : Cell) : Bool :=
  NQ.le c.lo c.hi &&
    c.rows.all (fun r => varsOK c r.1 && gateOK c c.lo r.1 && gateOK c c.hi r.1) &&
    (List.range (Nat.add c.M 4)).all (fun t =>
      NQ.le (NQ.add (objective t) (load (fun r => minus r) t c.rows)) (load (plus c) t c.rows)) &&
    NQ.le (value c c.lo c.rows) bound && NQ.le (value c c.hi c.rows) bound

/-- The cells pass and chain from `start` to `finish`. -/
def chainOK (start finish : NQ) : List Cell → Bool
  | [] => NQ.le finish start
  | c :: cs => NQ.le c.lo start && cellOK c && chainOK c.hi finish cs

end Erdos361.Certificates.T7Windows
