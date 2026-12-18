module

public import Mathlib.Data.List.Range

/-!
# Kernel checker for the rank bound of the doubled pair

The rank bound for the doubled pair of anchor A1 uses `s = c = 67/220`,
`a₀ = 327/5000` and `ℓ₀ = 1/2 + a₀`. Two finite checks cover all odd indices `e ≥ 11`
other than `13, 15, 21, 35, 105`.

`indexOK` checks one index `e ≤ 511`. An `Index` holds `e`, a pair sum `Q₀` and an arity for each
rank `j ≤ h = (e - 1)/2`. The test checks that every pair of ranks with sum `Q₀` and every
nonzero arity pass the rank condition of all divisors `d > 1` of `e` with `d ∤ 105`, and that the
bound with `m` unpaired ranks of these widths and `Q₀ - 1 - 2m` paired ranks is at most `num/den`
for every `m` with `2m + 1 ≤ Q₀`. Scales of least elements are in units of `1/U` with
`U = 46200000`, so `c`, `a₀` and `ℓ₀/k` for `k ≤ 8` are integers.

`knotsOK` checks the cover of `[0, 5/18]` by the cells between consecutive knots, for `e ≥ 513`.
The step-integral bound `F` is affine on every cell that contains no threshold of
the step function `G` in its interior, so its values at the knots bound it. A knot `x` stands for
`z = x/Z` with `Z = 43758`, and `F` is evaluated times `Z W` with `W = 2743626600000`.

All arithmetic is `Nat` literal arithmetic.
-/

@[expose] public section

namespace Erdos361.Certificates.A1Rank

/-- One index of the finite range. -/
structure Index where
  /-- The index. -/
  e : ℕ
  /-- The pair sum `Q₀`. -/
  q0 : ℕ
  /-- The arity of each rank `1, …, h`, or `0` for none. -/
  arities : List ℕ

namespace Kernel

/-- The indices of the finite range: the odd `11 ≤ e ≤ 511` other than `13, 15, 21, 35, 105`. -/
def indexRange : List ℕ :=
  (List.range' 11 251 2).filter fun e =>
    !(Nat.beq e 13 || Nat.beq e 15 || Nat.beq e 21 || Nat.beq e 35 || Nat.beq e 105)

/-- The height `H_d` of a divisor `d` of `e`: `(e + 1)/2` for `d = e`, else `(d - 1)/2`. -/
def height (e d : ℕ) : ℕ := cond (Nat.beq d e) (Nat.div (Nat.add e 1) 2) (Nat.div (Nat.sub d 1) 2)

/-- The divisors `d > 1` of `e` with `d ∤ 105`. -/
def divisors (e : ℕ) : List ℕ :=
  (List.range' 2 (Nat.sub e 1)).filter fun d =>
    Nat.beq (Nat.mod e d) 0 && !Nat.beq (Nat.mod 105 d) 0

/-- `k` copies of rank `j` pass the rank condition of every divisor in `D`. -/
def copies (e : ℕ) (D : List ℕ) (k j : ℕ) : Bool :=
  D.all fun d => Nat.ble (height e d) (Nat.mul k (Nat.div (Nat.mul j d) e))

/-- The ranks `j` and `j'` pass the rank condition of every divisor in `D`. -/
def pair (e : ℕ) (D : List ℕ) (j j' : ℕ) : Bool :=
  D.all fun d => Nat.ble (height e d) (Nat.add (Nat.div (Nat.mul j d) e) (Nat.div (Nat.mul j' d) e))

/-- Every pair `(j, q - j)` of ranks at most `h` passes. -/
def pairsOK (e : ℕ) (D : List ℕ) (h q : ℕ) : Bool :=
  (List.range' (Nat.sub q h) (Nat.sub (Nat.add (Nat.mul 2 h) 1) q)).all fun j =>
    pair e D j (Nat.sub q j)

/-- Every nonzero arity `k` of a rank `j, j + 1, …` passes with `k` copies. -/
def aritiesOK (e : ℕ) (D : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, k :: ks => (Nat.beq k 0 || copies e D k j) && aritiesOK e D (Nat.succ j) ks

/-- `s = c = 67/220`, times `U`. -/
def sU : ℕ := 14070000

/-- `a₀ = 327/5000`, times `U`. -/
def a0U : ℕ := 3021480

/-- `ℓ₀ = 2827/5000`, times `U`. -/
def l0U : ℕ := 26121480

/-- The common denominator `U` of the scales. -/
def unit : ℕ := 46200000

/-- The width of a rank of arity `k`, times `U`: `s - ℓ₀/k`, or `s - a₀` for `k = 0`. -/
def width (k : ℕ) : ℕ := cond (Nat.beq k 0) (Nat.sub sU a0U) (Nat.sub sU (Nat.div l0U k))

/-- The bound with `m` unpaired ranks of total width `acc` and `q - 1 - 2m` paired ranks of
width `s - ℓ₀/2` is at most `num/den`. -/
def boundOK (num den e q m acc : ℕ) : Bool :=
  Nat.ble
    (Nat.mul (Nat.add (Nat.add (Nat.sub sU a0U) acc)
      (Nat.mul (Nat.sub (Nat.sub q 1) (Nat.mul 2 m)) (Nat.sub sU (Nat.div l0U 2)))) den)
    (Nat.mul num (Nat.mul unit e))

/-- `boundOK` holds at `m, m + 1, …` with `2m + 1 ≤ q`, where `acc` is the total width of the
first `m` ranks and the arities of the later ranks follow. -/
def boundsOK (num den e q : ℕ) : ℕ → ℕ → List ℕ → Bool
  | m, acc, [] => Nat.blt q (Nat.add (Nat.mul 2 m) 1) || boundOK num den e q m acc
  | m, acc, k :: ks =>
    (Nat.blt q (Nat.add (Nat.mul 2 m) 1) || boundOK num den e q m acc) &&
      boundsOK num den e q (Nat.succ m) (Nat.add acc (width k)) ks

/-- The knot `5/18`, times `Z`. -/
def knotEnd : ℕ := 12155

/-- The common denominator `Z` of the knots. -/
def knotUnit : ℕ := 43758

/-- The thresholds `1/9, 2/17, 2/13, 2/11, 2/9, 3/11` of `G`, times `Z`, each with the
increment of `G` there, times `W`. -/
def steps : List (ℕ × ℕ) :=
  [(4862, 14472630315), (5148, 64635269985), (6732, 51708215988), (7956, 77562323982),
    (9724, 129270539970), (11934, 258541079940)]

/-- The total of the increments of `G` at thresholds below `x`, times `(x - θ)`. -/
def hinges (x : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => Nat.add (Nat.mul p.2 (Nat.sub x p.1)) (hinges x ps)

/-- `F(x/Z) ≤ num/W`: the positive terms of `Z W F(x/Z)` are at most `Z num` plus the negative
terms. -/
def knotOK (num x : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.add 55966382231760 (Nat.mul x 656125830360)) (Nat.mul 24310 59935770180))
    (Nat.add (Nat.mul knotUnit num) (Nat.add (Nat.mul (Nat.mul 2 x) 59935770180) (hinges x steps)))

/-- The cell `[lo, hi]` is nonempty and has no threshold in its interior. -/
def cellOK (lo hi : ℕ) : Bool :=
  Nat.blt lo hi && steps.all fun p => Nat.ble p.1 lo || Nat.ble hi p.1

/-- Each knot passes `knotOK`, consecutive knots bound a cell that passes `cellOK`, and the last
knot is `5/18`. -/
def cellsOK (num : ℕ) : List ℕ → Bool
  | [] => false
  | [x] => knotOK num x && Nat.beq x knotEnd
  | x :: y :: l => knotOK num x && cellOK x y && cellsOK num (y :: l)

end Kernel

/-- The test of one index: `h + 1 ≤ Q₀`, one arity per rank, every pair with sum `Q₀` and every
nonzero arity pass, and the bound is at most `num/den` at every `m` with `2m + 1 ≤ Q₀`. -/
def indexOK (num den : ℕ) (r : Index) : Bool :=
  Nat.ble (Nat.add (Nat.div (Nat.sub r.e 1) 2) 1) r.q0 &&
    Nat.beq r.arities.length (Nat.div (Nat.sub r.e 1) 2) &&
    Kernel.pairsOK r.e (Kernel.divisors r.e) (Nat.div (Nat.sub r.e 1) 2) r.q0 &&
    Kernel.aritiesOK r.e (Kernel.divisors r.e) 1 r.arities &&
    Kernel.boundsOK num den r.e r.q0 0 0 r.arities

/-- The test of the knots: they start at `0` and pass `Kernel.cellsOK`, so the step-integral
bound is at most `num/W` on `[0, 5/18]`. -/
def knotsOK (num : ℕ) (knots : List ℕ) : Bool :=
  Nat.beq (knots.headD 1) 0 && Kernel.cellsOK num knots

end Erdos361.Certificates.A1Rank
