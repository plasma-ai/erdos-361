module

public import Erdos361.Certificates.Kernel

/-! # Kernel checker for the row 19 branch trees -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The family of a base row. -/
inductive Family where
  /-- A singleton cap `z_i ≤ min (u, s - (i + 1) l, ρ u)`. -/
  | slot
  /-- A prefix cap on the windows from `i` down. -/
  | prefixCap
  /-- A nesting row `z_i ≤ z_{i - 1}`. -/
  | order
  /-- A pure-word cap on one window. -/
  | pure
  /-- A word cap on several windows. -/
  | word
  /-- A two-window word cap. -/
  | binary
  /-- A doubled or tripled pair cap. -/
  | pair
  /-- A cap on a block of consecutive windows. -/
  | block
  /-- A doubled block pair. -/
  | blockPair
  /-- A word on two blocks. -/
  | blockBinary
  /-- A moving-pair row. -/
  | moving
  /-- The saturated fourfold top row `z_0 ≤ u / 4`. -/
  | earlyTop
  deriving DecidableEq

/-- A row `∑ (pos q - neg q) z_q ≤ rhs` on the windows, with dense coefficient lists. -/
structure Row where
  /-- The nonnegative coefficients, by window. -/
  pos : List ℕ
  /-- The negated negative coefficients, by window. -/
  neg : List ℕ
  /-- The right side. -/
  rhs : NQ

/-- A base row with its family and integer parameters. -/
structure BaseRow where
  /-- The row family. -/
  family : Family
  /-- The integer parameters of the row family. -/
  params : List ℕ
  /-- The row. -/
  row : Row

mutual
  /-- A branch tree: dual leaves, donor leaves and splits on one projected word. -/
  inductive Tree where
    /-- A dual certificate: row indices into the context with nonnegative multipliers. -/
    | leaf (dual : List (ℕ × NQ))
    /-- A leaf closed by a translated donor on the given prefix of windows. -/
    | receiver (pre : ℕ)
    /-- A split on a word row: the branch where the word row holds, then one branch for each
    rank option, where every window is at most its entry. -/
    | split (word : List ℕ) (rhs : NQ) (wordChild : Tree) (options : Branches)
  /-- The rank-option branches of a split. -/
  inductive Branches where
    /-- No further options. -/
    | nil
    /-- One option's window caps, its subtree and the remaining options. -/
    | cons (caps : List NQ) (child : Tree) (rest : Branches)
end

/-- The word row of a split. -/
def wordRow (word : List ℕ) (rhs : NQ) : Row := ⟨word, [], rhs⟩

/-- The unit row `z_q ≤ v`. -/
def unitRow (q : ℕ) (v : NQ) : Row := ⟨List.replicate q 0 ++ [1], [], v⟩

/-- The unit rows of the caps of one rank option. -/
def capRows (caps : List NQ) : List Row := caps.mapIdx unitRow

/-- The sum of a function of the dual entries, using kernel-form arithmetic. -/
def dualSum (f : ℕ × NQ → NQ) : List (ℕ × NQ) → NQ
  | [] => NQ.ofNat 0
  | p :: ps => NQ.add (f p) (dualSum f ps)

/-- The row of a context at an index, or the zero row past the end. -/
def rowAt (ctx : List Row) (i : ℕ) : Row := ctx.getD i ⟨[], [], NQ.ofNat 0⟩

/-- A dual leaf: valid indices, load at least one on every window and cost at most `B`. -/
def leafOK (size : ℕ) (B : NQ) (ctx : List Row) (dual : List (ℕ × NQ)) : Bool :=
  dual.all (fun p => Nat.blt p.1 ctx.length) &&
  (List.range size).all (fun q =>
    NQ.le (NQ.add (NQ.ofNat 1)
        (dualSum (fun p => NQ.nsmul ((rowAt ctx p.1).neg.getD q 0) p.2) dual))
      (dualSum (fun p => NQ.nsmul ((rowAt ctx p.1).pos.getD q 0) p.2) dual)) &&
  NQ.le (dualSum (fun p => NQ.mul p.2 (rowAt ctx p.1).rhs) dual) B

mutual
  /-- Check every dual leaf of a tree, extending the context along each branch. -/
  def checkTree (size : ℕ) (B : NQ) (ctx : List Row) : Tree → Bool
    | .leaf dual => leafOK size B ctx dual
    | .receiver _ => true
    | .split word rhs child options =>
      checkTree size B (ctx ++ [wordRow word rhs]) child && checkBranches size B ctx options
  /-- Check every option branch of a split. -/
  def checkBranches (size : ℕ) (B : NQ) (ctx : List Row) : Branches → Bool
    | .nil => true
    | .cons caps child rest =>
      checkTree size B (ctx ++ capRows caps) child && checkBranches size B ctx rest
end

/-- One accepted scale cell `[lo, hi]` of a ledger run. -/
structure Cell where
  /-- The least minimum scale of the cell. -/
  lo : NQ
  /-- The greatest minimum scale of the cell. -/
  hi : NQ
  /-- The number of windows. -/
  size : ℕ
  /-- The base rows used by the tree, as indexed by its leaves. -/
  base : List BaseRow
  /-- The branch tree. -/
  tree : Tree

/-- The rows of the base context. -/
def Cell.rows (c : Cell) : List Row := c.base.map BaseRow.row

/-- The tree of a cell is checked against the benchmark, and the windows reach down to the
minimum scale throughout the cell. -/
def cellOK (cutoff B : NQ) (c : Cell) : Bool :=
  checkTree c.size B c.rows c.tree && NQ.le cutoff (NQ.nsmul (Nat.succ c.size) c.lo) &&
  NQ.le c.lo c.hi

/-- Consecutive cells cover the scales from `reach` to `finish`. -/
def chainOK (finish : NQ) : NQ → List Cell → Bool
  | reach, [] => NQ.le finish reach
  | reach, c :: cs => NQ.le c.lo reach && chainOK finish (NQ.max reach c.hi) cs

/-- A contiguous range of accepted cells of one ledger run. -/
structure Run where
  /-- The cutoff of the run. -/
  cutoff : NQ
  /-- The benchmark of the run. -/
  benchmark : NQ
  /-- The least minimum scale of the range. -/
  low : NQ
  /-- The greatest minimum scale of the range. -/
  high : NQ
  /-- The accepted cells, in scale order. -/
  cells : List Cell

/-- Every cell of the range passes, and the cells cover the range. -/
def runOK (r : Run) : Bool :=
  r.cells.all (cellOK r.cutoff r.benchmark) && chainOK r.high r.low r.cells && NQ.lt r.low r.high

end Erdos361.Certificates.T4Generator
