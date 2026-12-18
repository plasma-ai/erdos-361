module

public import Erdos361.Certificates.Row25High.Geometry

/-! # Arithmetic of the pure-window rows in High -/

@[expose] public section

namespace Erdos361.Certificates.Row25High

/-- The greatest least scale on the clipped cell. -/
def Cell.scaleHi (c : Cell) : ℚ :=
  min (1 / 10) (c.zHi * c.sHi)

/-- An upper bound on the occupied width of a window, given its position. -/
def Cell.hostBound (c : Cell) (i : ℕ) : ℚ :=
  if i + 1 < c.size then c.scaleHi else c.maxAt ⟨1, -((i : ℚ) + 1), 0⟩

/-- The gain in the large-order rank bound at even arity. -/
def pureExtra (h : ℕ) : ℕ :=
  h - 2 - (if h % 2 = 0 then 1 else 0)

/-- Ranks admitted by omission and the repeated-label checks at orders eight and nine. -/
def pureRankOK (h e r : ℕ) : Bool :=
  decide (0 < e ∧ ¬ e ∣ 4620 ∧ 1 ≤ r ∧
    h * (r - 1) + 2 + (if h % 2 = 0 then 2 - e % 2 else 0) ≤ e ∧
    (e = 8 ∨ e = 9 → r = 1))

/-- A forced arity hits the target by ordinary growth or by half-word reflection. -/
def pureForceOK (h e r H : ℕ) : Bool :=
  decide (2 ≤ H ∧ H ≤ 2 * h ∧
    (e < H * (r - 1) + 2 ∨ H % 2 = 0 ∧ e < H * (r - 1) + 2 + (2 - e % 2)))

/-- Check an order by host packing or a forced word after lowering the window. -/
def pureOrderOK (c : Cell) (i h e r : ℕ) (trim cap : ℚ) : Bool :=
  decide ((r : ℚ) * c.hostBound i ≤ (e : ℚ) * cap) ||
    (decide (((r : ℚ) - 1 / 2) * c.scaleHi ≤ (e : ℚ) * cap) &&
      (List.range (2 * h + 1)).any (fun H =>
        pureForceOK h e r H &&
        c.affineOK ⟨H, (H : ℚ) * ((r : ℚ) - 1 - i), -(H : ℚ) * (trim + e * cap) - 1⟩))

/-- Check the budget, the large-order rate, and the small-order cases
of a pure row with period and target equal to the original ones. -/
def pureOK (c : Cell) (i h : ℕ) (trim rhs : ℚ) : Bool :=
  let cap := rhs - trim
  decide (i < c.size ∧ 6 ≤ h ∧ 0 ≤ trim) &&
    c.affineOK ⟨-1, (i : ℚ) + 1, trim⟩ &&
    c.affineOK ⟨h, -((h : ℚ) * i + 1), -(h : ℚ) * trim - 1⟩ &&
    decide (c.scaleHi / h ≤ cap ∧
      c.hostBound i * (1 + (pureExtra h : ℚ) / 80) / h ≤ cap) &&
    (List.range 80).all (fun e => (List.range 80).all (fun r =>
      !pureRankOK h e r || pureOrderOK c i h e r trim cap))

end Erdos361.Certificates.Row25High
