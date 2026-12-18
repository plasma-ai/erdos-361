module

public import Erdos361.Certificates.Dual
public import Erdos361.Certificates.Kernel

/-! # Rows of the planar systems at the row-zero cutoff

A case has `q` lines, the zero line at position `z`, the scale index `K = k` and a branch `d`
for the zero line: `d = 0` is large doubling, and otherwise `d` is the difference step of the
zero line, where `d = 32` stands for every step from 32 on. The variables are the line masses
`x i` for `i < q`, the sumset defects `x (q + i)` of the zero line with line `i`, and the
normalized number of holes `x (2 * q)` of the zero line.
-/

@[expose] public section

namespace Erdos361.Certificates.Row0Planes

/-- A sparse linear row `∑ c x ≤ b`, with its nonnegative and nonpositive parts. -/
structure LinRow where
  pos : List (ℕ × NQ)
  neg : List (ℕ × NQ)
  bpos : NQ
  bneg : NQ

/-- The value of a sparse linear form. -/
noncomputable def form (terms : List (ℕ × NQ)) (x : ℕ → ℝ) : ℝ :=
  (terms.map fun t => (t.2.val : ℝ) * x t.1).sum

/-- The row holds at `x`. -/
def LinRow.Holds (r : LinRow) (x : ℕ → ℝ) : Prop :=
  form r.pos x - form r.neg x ≤ (r.bpos.val : ℝ) - r.bneg.val

/-- A named row of a planar system. -/
inductive Spec where
  | path (steps : List Bool)
  | extent (i : ℕ)
  | large
  | vacancy
  | host
  | growth
  | scale
  | ceiling

/-- The cells of a monotone path from `(i, j)`, where `true` steps in the first coordinate. -/
def cells (i j : ℕ) : List Bool → List (ℕ × ℕ)
  | [] => [(i, j)]
  | b :: bs => (i, j) :: cells (cond b (i + 1) i) (cond b j (j + 1)) bs

/-- The terms of one cell: both line masses, and the defect of the zero line with the other
line when one coordinate is the zero line. -/
def cellTerms (q z : ℕ) (c : ℕ × ℕ) : List (ℕ × NQ) :=
  (c.1, NQ.ofNat 1) :: (c.2, NQ.ofNat 1) ::
    cond (Nat.beq c.1 z) [(q + c.2, NQ.ofNat 1)]
      (cond (Nat.beq c.2 z) [(q + c.1, NQ.ofNat 1)] [])

/-- The number of sites per minimum class above the least height of line `i`. -/
def multiplicity (q z k i : ℕ) : ℕ :=
  let v := cond (Nat.blt z i) (q - i) (i + 1)
  ((k + 1) * v + v) / (v + 1)

/-- The conductor ceiling of a zero-line ray at a step that need not divide the target. -/
def rayCeiling (d : ℕ) : NQ :=
  match d with
  | 8 => ⟨1, 3⟩
  | 9 => ⟨7, 24⟩
  | 17 => ⟨1, 4⟩
  | 19 => ⟨1, 4⟩
  | 23 => ⟨29, 149⟩
  | 24 => ⟨1, 7⟩
  | 29 => ⟨32, 164⟩
  | 31 => ⟨4, 20⟩
  | _ => ⟨7, 29⟩

/-- The linear row of a named row. -/
def Spec.row (q z k d : ℕ) : Spec → LinRow
  | .path steps => ⟨(cells 0 0 steps).flatMap (cellTerms q z), [], ⟨56, 458⟩, NQ.ofNat 0⟩
  | .extent i => ⟨[(i, NQ.ofFrac k (multiplicity q z k i))], [(z, NQ.ofNat 1), (q + i, NQ.ofNat 1)],
      NQ.ofNat 0, NQ.ofNat 0⟩
  | .large => ⟨[(z, NQ.ofNat 1)], [(q + z, NQ.ofNat 1)], NQ.ofNat 0, NQ.ofNat 0⟩
  | .vacancy => ⟨[(2 * q, NQ.ofNat 1)], [(q + z, NQ.ofNat 1)], NQ.ofNat 0, NQ.ofNat 0⟩
  | .host => ⟨[(z, NQ.ofNat 1), (2 * q, NQ.ofNat 1)], [], NQ.ofFrac 7 (30 * d), NQ.ofNat 0⟩
  | .growth => ⟨[(z, NQ.ofNat 1)], [(2 * q, NQ.ofNat k)], NQ.ofNat 0, NQ.ofNat 0⟩
  | .scale => ⟨[], [(2 * q, NQ.ofNat 1)], NQ.ofNat 0, NQ.ofFrac 7 (30 * ((k + 1) * d))⟩
  | .ceiling => ⟨[], [(2 * q, NQ.ofNat 1)], NQ.ofNat 0, NQ.divNat (rayCeiling d) (2 * d)⟩

/-- Whether a named row belongs to the case. -/
def Spec.ok (q z d : ℕ) : Spec → Bool
  | .path steps => Nat.beq steps.length (2 * q - 2) && Nat.beq (steps.count true) (q - 1)
  | .extent i => Nat.blt i q && !Nat.beq i z
  | .large => Nat.beq d 0
  | .vacancy => !Nat.beq d 0
  | .host => !Nat.beq d 0
  | .growth => Nat.beq d 32
  | .scale => !Nat.beq d 0 && !Nat.beq d 32
  | .ceiling => !Nat.beq d 0 && !Nat.beq d 32

/-- Every row of the case holds at `x`. -/
def RowsHold (q z k d : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ sp : Spec, sp.ok q z d = true → (sp.row q z k d).Holds x

end Erdos361.Certificates.Row0Planes
