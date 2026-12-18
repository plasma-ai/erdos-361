module

public import Erdos361.Certificates.Row25High.Mixed
public import Erdos361.Certificates.LevBranches.Eliminate
public import Mathlib.Data.Fin.VecNotation

/-! # Exact donor span elimination for Row 25 High -/

@[expose] public section

namespace Erdos361.Certificates.Row25High

/-- The least scale in a nonempty clipped cell. -/
def Cell.scaleLo (c : Cell) : ℚ :=
  c.zLo * c.sLo

/-- An upper bound on the donor span at position `i`. -/
def Cell.spanBound (c : Cell) (i : ℕ) : ℚ :=
  c.maxAt ⟨1, -((i : ℚ) + 1), 0⟩

/-- All arities are compatible when twice the minimum lies below the donor cutoff. -/
def Cell.donorStride (c : Cell) (i d : ℕ) : ℕ :=
  if c.strictAffineOK ⟨-1, (i : ℚ) + 2, 0⟩ then 1 else d

/-- The first multiple of the stride at or above twice the Lev parameter. -/
def firstArity (k stride : ℕ) : ℕ :=
  ((2 * k + stride - 1) / stride) * stride

/-- Encode an exact rational in the format of the existing elimination checker. -/
def signed (q : ℚ) : SQ :=
  ⟨NQ.ofFrac q.num.toNat q.den, NQ.ofFrac (-q.num).toNat q.den⟩

/-- The encoding preserves its rational value. -/
theorem signed_val (q : ℚ) : (signed q).val = q := by
  have hn : (q.num.toNat : ℤ) - ((-q.num).toNat : ℤ) = q.num := by omega
  have hn' : (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) = q.num := by exact_mod_cast hn
  simp only [signed, SQ.val, NQ.val_ofFrac _ (Nat.pos_of_ne_zero q.den_ne_zero)]
  rw [← sub_div, hn', Rat.num_div_den]

/-- A linear constraint on the donor span and mass. -/
def donorRow (w p rhs : ℚ) (strict : Bool := false) : LevBranches.Row 2 :=
  ⟨![signed w, signed p], signed rhs, strict⟩

/-- The conditions common to each candidate pair of adjacent arities. -/
def donorBase (c : Cell) (i d k : ℕ) (cap : ℚ) : List (LevBranches.Row 2) :=
  [donorRow (-1) (d * k : ℕ) 0,
    donorRow 1 (-((d : ℚ) * (k + 1))) 0,
    donorRow 1 0 (c.spanBound i),
    donorRow 0 (-1) 0,
    donorRow 0 (-1) (-cap) true]

/-- The lower endpoint at the first compatible arity above the target. -/
def donorLower (c : Cell) (d k q H : ℕ) : LevBranches.Row 2 :=
  donorRow (-(2 * (k : ℚ))) ((k : ℚ) * (k + 1) * d) ((H : ℚ) * c.scaleHi - 1 / q)

/-- The upper endpoint at the preceding compatible arity. -/
def donorUpper (c : Cell) (d k q H : ℕ) : LevBranches.Row 2 :=
  donorRow (H - 2 * (k : ℚ)) ((k : ℚ) * (k + 1) * d) (1 / (q : ℚ) - H * c.scaleLo)

/-- Each compatible adjacent-arity case refutes excess over the claimed cap. -/
def donorTargetOK (c : Cell) (i d k q : ℕ) (cap : ℚ) : Bool :=
  let step := c.donorStride i d
  let first := firstArity k step
  decide (q * d ∣ 4620 ∧ 0 < q ∧ 1 / (q : ℚ) ≤ (first + 20 * step : ℕ) * c.scaleLo) &&
    (List.range 21).all fun j =>
      let lower := donorLower c d k q (first + j * step)
      let previous := if j = 0 then [] else [donorUpper c d k q (first + (j - 1) * step)]
      LevBranches.infeasible (lower :: previous ++ donorBase c i d k cap)

/-- One donor type passes by host packing or by its adjacent Lev intervals at a divided target. -/
def donorTypeOK (c : Cell) (i d k : ℕ) (cap : ℚ) : Bool :=
  decide (c.spanBound i ≤ (d : ℚ) * k * cap) ||
    (List.range' 1 18).any (fun q => donorTargetOK c i d k q cap)

/-- The donor row without splitting on its type. -/
def donorOK (c : Cell) (i : ℕ) (cap : ℚ) : Bool :=
  decide (c.spanBound i / 8 ≤ cap) &&
    donorTypes.all (fun dk => donorTypeOK c i dk.1 dk.2 cap)

end Erdos361.Certificates.Row25High
