module

public import Erdos361.Certificates.T4Generator.HighRate

/-! # Sharp fiber costs for the middle power rows -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

open T4Generator

/-- The label cost bound `π₁ = (t - (1 - δ) Y)₊`. -/
def sharpSingle (p d e : ℕ) (tp : HighTuple) : NQ :=
  NQ.tsub tp.top (NQ.mul ⟨d - (highSize p d e * d - p * e), d - 1⟩ tp.scale)

/-- The least-member bound of one label: the largest `(1 - π₂ - (m - 2) π₁)₊ / j` over its
witnesses. -/
def sharpLeast (p d e : ℕ) (tp : HighTuple) (ws : List (ℕ × ℕ)) : NQ :=
  ws.foldr (fun w l => NQ.max l (NQ.divNat (NQ.tsub (NQ.ofNat 1)
    (NQ.add (highPair p d e tp) (NQ.nsmul (w.1 - 2) (sharpSingle p d e tp)))) w.2)) (NQ.ofNat 0)

/-- The label bound `∑_{r < e} (C - L_r)₊` of a support. -/
def sharpWidth (p d e : ℕ) (s : HighSupport) (tp : HighTuple) : NQ :=
  (List.range e).foldr (fun r acc =>
    NQ.add (NQ.tsub tp.cutoff (sharpLeast p d e tp (s.wit.getD r []))) acc) (NQ.ofNat 0)

/-- Every listed support at every order has label bound at most `e B`. -/
def sharpTupleOK (p d : ℕ) (cases : List (ℕ × ℕ × List HighSupport)) (tp : HighTuple) : Bool :=
  cases.all fun c => c.2.2.all fun s => NQ.le (sharpWidth p d c.1 s tp) (NQ.nsmul c.1 tp.bench)

end Erdos361.Certificates.Row1Middle
