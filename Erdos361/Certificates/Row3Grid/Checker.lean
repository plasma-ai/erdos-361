module

public import Erdos361.Certificates.Kernel

/-! # The physical mesh of range C of row 3: the checker

The mesh omits the tripled pair. A leaf is a closed cell `[lo, hi]` of least scales `a`.
In units of the least member `x`, with `N = 1/a` in `[nlo, nhi] = [1/hi, 1/lo]`, the prefix
through `c nhi`, `c = 67/220`, is cut into `size` bins of width `1/8` ending at
`t_i = c nhi - (size - 1 - i)/8`, and bin `0` starts at `1`. The window `(i, p)` is the bins
`max(0, i + 1 - 8p), …, i`, the last `p` units of length through `t_i`. Each row bounds a sum of
bin masses:

* `site i`: bin `i` by its width;
* `shift i`: bin `i - 8` by bin `i`, a translation by `x`;
* `doubled i j p`: the windows `(i, p)` and `(j, p)` by `p/2 + max(0, t_i + t_j - (nlo + p)/2)`,
  the doubled pair at step `p x` after a trim;
* `power h i p`, `6 ≤ h ≤ 9`: the window `(i, p)` by `β_h p + max(0, t_i - (nlo + p)/h)`;
* `pure h i p`: the window `(i, p)`, `h t_i ≤ nlo + p`, by `max(p/h, C_h min(p, t_i - 1))`;
* `lev i`: the prefix through `t_i` by the translated Lev cap `levCap`.

A leaf passes when its weighted rows, with each bin of load below one topped up by its site
row, bound the total mass by `μ nlo`, `μ = 3/55`. Everything computes on `NQ`. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Grid

/-- A row of the mesh. -/
inductive Row where
  /-- Bin `i` by its width. -/
  | site (i : ℕ)
  /-- Bin `i - 8` by bin `i`. -/
  | shift (i : ℕ)
  /-- The windows `(i, p)` and `(j, p)` by the doubled pair at step `p x`. -/
  | doubled (i j p : ℕ)
  /-- The window `(i, p)` by the cap of arity `h` at step `p x`. -/
  | power (h i p : ℕ)
  /-- The window `(i, p)` by the pure projected power of arity `h`. -/
  | pure (h i p : ℕ)
  /-- The prefix through `t_i` by the translated Lev cap. -/
  | lev (i : ℕ)

/-- A leaf: the cell `[lo, hi]` of least scales and its weighted rows. -/
structure Leaf where
  /-- The least scale. -/
  lo : NQ
  /-- The greatest scale. -/
  hi : NQ
  /-- The rows with their weights. -/
  rows : List (Row × NQ)

/-- The cutoff `67/220`. -/
def cut : NQ := ⟨67, 219⟩

/-- `μ = 3/55`. -/
def mu : NQ := ⟨3, 54⟩

/-- One. -/
def one : NQ := ⟨1, 0⟩

/-- The least scale of range C, `1/25`. -/
def least : NQ := ⟨1, 24⟩

/-- The sum of a list. -/
def sum : List NQ → NQ
  | [] => ⟨0, 0⟩
  | x :: rest => NQ.add x (sum rest)

/-- The maximum of `acc` and a list. -/
def maxList : NQ → List NQ → NQ
  | acc, [] => acc
  | acc, x :: rest => maxList (NQ.max acc x) rest

/-- The ceiling. -/
def ceilNat (q : NQ) : ℕ := Nat.div (Nat.add q.num q.denPred) q.den

/-! ## The translated Lev cap -/

/-- The first arity `h₀ = d ⌈2j/d⌉` of the multiples of `d` from `2j`. -/
def firstArity (d j : ℕ) : ℕ := Nat.mul d (Nat.div (Nat.sub (Nat.add (Nat.mul 2 j) d) 1) d)

/-- The case `L_{h₀} ≥ N` of step `d` and parameter `j`: `m ≤ (t - 1)/(d j)` and
`j (j + 1) d m ≤ h₀ - 2j + 2j t - nlo`. -/
def levEntry (t nlo : NQ) (d j : ℕ) : NQ :=
  NQ.min (NQ.divNat (NQ.tsub t one) (Nat.mul d j))
    (NQ.divNat
      (NQ.tsub (NQ.add (NQ.ofNat (firstArity d j)) (NQ.nsmul (Nat.mul 2 j) t))
        (NQ.add (NQ.ofNat (Nat.mul 2 j)) nlo))
      (Nat.mul (Nat.mul j (Nat.succ j)) d))

/-- The bracket `U_H ≤ N ≤ L_{H + d}`: the rising lines `(t - 1)/(d j)` and `L_{H + d}` at `t`,
and their crossings with the falling line `U_H`. -/
def levBracket (t nlo nhi : NQ) (d j H : ℕ) : NQ :=
  NQ.min
    (NQ.min (NQ.divNat (NQ.tsub t one) (Nat.mul d j))
      (NQ.divNat
        (NQ.tsub (NQ.add (NQ.ofNat (Nat.add H d)) (NQ.nsmul (Nat.mul 2 j) t))
          (NQ.add (NQ.ofNat (Nat.mul 2 j)) nlo))
        (Nat.mul (Nat.mul j (Nat.succ j)) d)))
    (NQ.min
      (NQ.divNat (NQ.tsub nhi (NQ.ofNat H)) (Nat.mul (Nat.mul d j) (Nat.sub (Nat.succ H) j)))
      (NQ.divNat
        (NQ.tsub
          (NQ.add (NQ.nsmul (Nat.mul 2 j) nhi)
            (NQ.ofNat (Nat.mul (Nat.sub H (Nat.mul 2 j)) (Nat.sub (Nat.add H d) (Nat.mul 2 j)))))
          (NQ.add (NQ.ofNat (Nat.mul (Nat.mul 4 j) j)) (NQ.nsmul (Nat.sub H (Nat.mul 2 j)) nlo)))
        (Nat.mul H (Nat.mul (Nat.mul j (Nat.succ j)) d))))

/-- The number of brackets `H = h₀ + d i ≤ ⌊nhi⌋`. -/
def bracketCount (nhi : NQ) (d j : ℕ) : ℕ :=
  cond (Nat.ble (firstArity d j) (NQ.floorNat nhi))
    (Nat.succ (Nat.div (Nat.sub (NQ.floorNat nhi) (firstArity d j)) d)) 0

/-- The cases of step `d` and parameter `j`. -/
def levCases (t nlo nhi : NQ) (d j : ℕ) : List NQ :=
  levEntry t nlo d j :: (List.range (bracketCount nhi d j)).map fun i =>
    levBracket t nlo nhi d j (Nat.add (firstArity d j) (Nat.mul d i))

/-- The steps and parameters with `d j ≤ 7`. -/
def levPairs : List (ℕ × ℕ) :=
  [(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 1), (2, 2), (2, 3), (3, 1),
    (3, 2), (4, 1), (5, 1), (6, 1), (7, 1)]

/-- The translated Lev cap of a prefix through `t`: `(t - 1)/8` for `d j ≥ 8`, and the cases of
`d j ≤ 7`. -/
def levCap (t nlo nhi : NQ) : NQ :=
  maxList (NQ.divNat (NQ.tsub t one) 8) (levPairs.flatMap fun dj => levCases t nlo nhi dj.1 dj.2)

/-! ## The mesh of a leaf -/

/-- `nlo = 1/hi`. -/
def nlo (L : Leaf) : NQ := NQ.div one L.hi

/-- `nhi = 1/lo`. -/
def nhi (L : Leaf) : NQ := NQ.div one L.lo

/-- The last grid point `c nhi`. -/
def top (L : Leaf) : NQ := NQ.mul cut (nhi L)

/-- The number of bins, `⌈8 (c nhi - 1)⌉`. -/
def size (L : Leaf) : ℕ := ceilNat (NQ.nsmul 8 (NQ.tsub (top L) one))

/-- The grid point `t_i = c nhi - (size - 1 - i)/8`. -/
def point (L : Leaf) (i : ℕ) : NQ := NQ.tsub (top L) ⟨Nat.sub (Nat.sub (size L) 1) i, 7⟩

/-- The width of bin `i`: `t_0 - 1` for bin `0`, else `1/8`. -/
def siteCap (L : Leaf) (i : ℕ) : NQ := cond (Nat.beq i 0) (NQ.tsub (point L 0) one) ⟨1, 7⟩

/-- The densities `β_h` of the caps of arities `6` to `9`. -/
def beta : ℕ → NQ
  | 6 => ⟨1, 5⟩
  | 7 => ⟨37, 249⟩
  | 8 => ⟨13, 99⟩
  | 9 => ⟨23, 199⟩
  | _ => ⟨0, 0⟩

/-- The densities `C_h` of the pure projected powers. -/
def pureCap : ℕ → NQ
  | 2 => ⟨1, 1⟩
  | 3 => ⟨3, 7⟩
  | 4 => ⟨5, 18⟩
  | 5 => ⟨4, 16⟩
  | 6 => ⟨3, 15⟩
  | 7 => ⟨3, 15⟩
  | 8 => ⟨3, 18⟩
  | 9 => ⟨4, 28⟩
  | 10 => ⟨3, 22⟩
  | _ => ⟨1, 7⟩

/-- Bin `x` lies in the window `(i, p)`: `i + 1 ≤ x + 8p` and `x ≤ i`. -/
def window (i p x : ℕ) : Bool := Nat.ble (Nat.succ i) (Nat.add x (Nat.mul 8 p)) && Nat.ble x i

/-- The positive coefficient of a row on bin `x`. -/
def posCoeff : Row → ℕ → ℕ
  | .site i, x => cond (Nat.beq x i) 1 0
  | .shift i, x => cond (Nat.beq (Nat.add x 8) i) 1 0
  | .doubled i j p, x => Nat.add (cond (window i p x) 1 0) (cond (window j p x) 1 0)
  | .power _ i p, x => cond (window i p x) 1 0
  | .pure _ i p, x => cond (window i p x) 1 0
  | .lev i, x => cond (Nat.ble x i) 1 0

/-- The negative coefficient of a row on bin `x`. -/
def negCoeff : Row → ℕ → ℕ
  | .shift i, x => cond (Nat.beq x i) 1 0
  | _, _ => 0

/-- The side conditions of a row. -/
def rowOK (L : Leaf) : Row → Bool
  | .site i => Nat.blt i (size L)
  | .shift i => Nat.ble 8 i && Nat.blt i (size L)
  | .doubled i j p => Nat.blt i (size L) && Nat.blt j (size L) && Nat.ble 1 p
  | .power h i p => Nat.ble 6 h && Nat.ble h 9 && Nat.blt i (size L) && Nat.ble 1 p
  | .pure h i p => Nat.ble 2 h && Nat.blt i (size L) && Nat.ble 1 p &&
      NQ.le (NQ.nsmul h (point L i)) (NQ.add (nlo L) (NQ.ofNat p))
  | .lev i => Nat.blt i (size L)

/-- The bound of a row. -/
def cap (L : Leaf) : Row → NQ
  | .site i => siteCap L i
  | .shift _ => ⟨0, 0⟩
  | .doubled i j p => NQ.add ⟨p, 1⟩
      (NQ.tsub (NQ.add (point L i) (point L j)) (NQ.divNat (NQ.add (nlo L) (NQ.ofNat p)) 2))
  | .power h i p => NQ.add (NQ.nsmul p (beta h))
      (NQ.tsub (point L i) (NQ.divNat (NQ.add (nlo L) (NQ.ofNat p)) h))
  | .pure h i p => NQ.max (NQ.ofFrac p h)
      (NQ.mul (pureCap h) (NQ.min (NQ.ofNat p) (NQ.tsub (point L i) one)))
  | .lev i => levCap (point L i) (nlo L) (nhi L)

/-- The weighted positive coefficients on bin `x`. -/
def loadPos (L : Leaf) (x : ℕ) : NQ := sum (L.rows.map fun r => NQ.nsmul (posCoeff r.1 x) r.2)

/-- The weighted negative coefficients on bin `x`. -/
def loadNeg (L : Leaf) (x : ℕ) : NQ := sum (L.rows.map fun r => NQ.nsmul (negCoeff r.1 x) r.2)

/-- The weight of the site row that tops the load of bin `x` up to one. -/
def residual (L : Leaf) (x : ℕ) : NQ := NQ.tsub (NQ.add one (loadNeg L x)) (loadPos L x)

/-- The weighted bounds of the rows and of the topping site rows. -/
def score (L : Leaf) : NQ :=
  NQ.add (sum (L.rows.map fun r => NQ.mul r.2 (cap L r.1)))
    (sum ((List.range (size L)).map fun x => NQ.mul (residual L x) (siteCap L x)))

/-- Check a leaf. -/
def leafOK (L : Leaf) : Bool :=
  NQ.le least L.lo && L.rows.all (fun r => rowOK L r.1) && NQ.le (score L) (NQ.mul mu (nlo L))

/-- The leaves chain from `prev` to `high`. -/
def chainOK : NQ → NQ → List Leaf → Bool
  | prev, high, [] => NQ.le prev high && NQ.le high prev
  | prev, high, L :: rest =>
    NQ.le prev L.lo && NQ.le L.lo prev && NQ.le L.lo L.hi && chainOK L.hi high rest

end Erdos361.Certificates.Row3Grid
