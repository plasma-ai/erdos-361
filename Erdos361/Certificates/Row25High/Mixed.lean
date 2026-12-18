module

public import Erdos361.Certificates.Row25High.Pure

/-! # Arithmetic of the mixed-window rows in High -/

@[expose] public section

namespace Erdos361.Certificates.Row25High

/-- The two nested inputs fit within the original word budget. -/
def pairFits (c : Cell) (i j h k : ℕ) : Bool :=
  decide (i < j ∧ j < c.size ∧ 0 < h ∧ 0 < k) &&
    c.strictAffineOK ⟨(h : ℚ) + k, -((h : ℚ) * i + (k : ℚ) * j + 1), -1⟩

/-- The full base mixed rows have four unchanged top slots and one shorter slot. -/
def mixed41OK (c : Cell) (j : ℕ) (ratio cap : ℚ) : Bool :=
  pairFits c 0 j 4 1 &&
    decide (0 ≤ ratio ∧ ratio ≤ 1 ∧ 131 / 128 * c.scaleHi ≤ cap) &&
    (decide (ratio = 1) || c.affineOK ⟨1, -((j : ℚ) + 1 + ratio), 0⟩) &&
    (List.range' 64 64).all (fun e =>
      decide (e ∣ 4620) ||
      (List.range' 1 e).all (fun r =>
        !decide (4 * r + 1 ≤ e + 3 ∧ 4 * r + (2 - e % 2) ≤ e + 2) ||
        let b := min r (e + 3 - 4 * r)
        decide ((4 * (r : ℚ) + (b : ℚ) * ratio) * c.scaleHi ≤ (e : ℚ) * cap)))

/-- The permissible rank of the shorter support in a fixed pair quotient. -/
def shortRank (h k e : ℕ) : ℕ :=
  let f := 2 - e % 2
  let H := h + k
  let j := h / 2 + k / 2
  let full := 1 + (e - 2 - (if h % 2 = 0 ∧ k % 2 = 0 then f else 0)) / H
  let half := if j = 0 then e else 1 + ((e - f) / 2 - 1) / j
  if (e = 8 ∨ e = 9) ∧ 6 ≤ H then 1 else min full half

/-- The shorter input fits its host at every fixed quotient order. -/
def shortOK (c : Cell) (i j h k : ℕ) (cap : ℚ) : Bool :=
  pairFits c i j h k &&
    decide ((1 + 126 / ((h : ℚ) + k)) / 128 * c.hostBound j ≤ cap) &&
    (List.range' 1 127).all (fun e => decide (e ∣ 4620) ||
      decide ((shortRank h k e : ℚ) * c.hostBound j ≤ (e : ℚ) * cap))

end Erdos361.Certificates.Row25High
