module

public import Erdos361.Certificates.T7Phase.Checker

/-! # Checker for the density cases of the phase cells

Each phase cell holds a case of the two density onsets, a floor `L` and a ceiling `D` for each of
the densities `3/8` and `5/18`. At a least scale
`a`, the onset of a density lies in the cell's case when `L(a)` is at most the onset and `D(a)`
is above it. Every pair of onsets, the onset of `5/18` at most that of `3/8`, must lie in the
case of some cell of the group.

The scale interval of a group splits into strata between the crossings of the threshold lines.
A stratum lists the distinct thresholds of the group in nondecreasing order at both of its ends,
so throughout, and gives each cell the positions of its case among them: a floor at position
`l - 1` (or none, `l = 0`) and a ceiling at position `d` (or none, `d = m`, the number of
thresholds). An onset with `k` thresholds at or below it lies in the case when `l ≤ k ≤ d`. The
check runs over every `k₄ ≤ k₃ ≤ m`. -/

@[expose] public section

namespace Erdos361.Certificates.T7Cases

open Cert8A (Aff)
open T7Phase (Cell)

/-- A stratum of the scale interval of a group. -/
structure Stratum where
  /-- The least scale. -/
  lo : NQ
  /-- The greatest scale. -/
  hi : NQ
  /-- The distinct thresholds, nondecreasing at both ends. -/
  ts : List Aff
  /-- For each cell, the positions `((l₃, d₃), (l₄, d₄))` of its case. -/
  pos : List ((ℕ × ℕ) × (ℕ × ℕ))

/-- `f ≤ f'` at both ends of the stratum. -/
def Stratum.affLe (st : Stratum) (f f' : Aff) : Bool :=
  SQ.le (f.eval st.lo) (f'.eval st.lo) && SQ.le (f.eval st.hi) (f'.eval st.hi)

/-- The threshold at position `i`. -/
def Stratum.at (st : Stratum) (i : ℕ) : Aff := st.ts.getD i ⟨SQ.ofNat 0, SQ.ofNat 0⟩

/-- The thresholds are nondecreasing at both ends. -/
def Stratum.sorted (st : Stratum) : Bool :=
  (List.range (st.ts.length - 1)).all fun i => st.affLe (st.at i) (st.at (i + 1))

/-- A floor at position `l - 1`, or none and `l = 0`. -/
def Stratum.lowOK (st : Stratum) : Option Aff → ℕ → Bool
  | none, l => Nat.beq l 0
  | some L, l => Nat.ble 1 l && Nat.ble l st.ts.length && st.affLe L (st.at (l - 1))

/-- A ceiling at position `d`, or none and `d = m`. -/
def Stratum.highOK (st : Stratum) : Option Aff → ℕ → Bool
  | none, d => Nat.beq d st.ts.length
  | some D, d => Nat.blt d st.ts.length && st.affLe (st.at d) D

/-- The positions of the case of a cell. -/
def Stratum.cellOK (st : Stratum) (c : Cell) (p : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  st.lowOK c.case3.1 p.1.1 && st.highOK c.case3.2 p.1.2 &&
    st.lowOK c.case4.1 p.2.1 && st.highOK c.case4.2 p.2.2

/-- Some case holds the onsets with `k₃` and `k₄` thresholds at or below them. -/
def Stratum.covers (st : Stratum) (k₃ k₄ : ℕ) : Bool :=
  st.pos.any fun p => Nat.ble p.1.1 k₃ && Nat.ble k₃ p.1.2 && Nat.ble p.2.1 k₄ &&
    Nat.ble k₄ p.2.2

/-- A stratum passes: its ends are ordered, its thresholds sorted, the positions of every cell
are right, and every pair `k₄ ≤ k₃ ≤ m` is covered. -/
def Stratum.ok (st : Stratum) (cells : List Cell) : Bool :=
  NQ.le st.lo st.hi && st.sorted && Nat.beq st.pos.length cells.length &&
    (cells.zip st.pos).all (fun cp => st.cellOK cp.1 cp.2) &&
    (List.range (st.ts.length + 1)).all fun k₃ => (List.range (k₃ + 1)).all fun k₄ =>
      st.covers k₃ k₄

/-- The strata cover `[x, hi]`: the first starts at or below `x` and reaches `hi`, or the rest
cover `[st.hi, hi]`. -/
def chainOK (x hi : NQ) : List Stratum → Bool
  | [] => false
  | st :: sts => NQ.le st.lo x && (NQ.le hi st.hi || chainOK st.hi hi sts)

/-- The cases of a group's cells cover every pair of onsets on its scale interval. -/
def casesOK (g : T7Phase.Group) (cells : List Cell) (strata : List Stratum) : Bool :=
  chainOK g.lo g.hi strata && strata.all fun st => st.ok cells

end Erdos361.Certificates.T7Cases
