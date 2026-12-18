module

public import Erdos361.Certificates.LowBandsDense.Levels

/-!
# Checks split into subtrees

The supports of an order and target form a tree: the children of a support extend it by one
label above its largest. A check whose tree is too large for one declaration splits into
subtrees. Each piece checks the LPs `lps` of the supports grown from a literal list of roots,
`tsupports`, so no declaration enumerates the supports of another piece. A node joins its own
LPs and the pieces grown from its children; `TreeSound.lean` proves the joins.

With `prune` the tree drops each child whose `k`-fold sums reach every residue: such sums are
periodic, so the child has no LP, and neither has any of its extensions, whose sums contain its
own.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Kernel

/-- The children of a support, without those whose sums reach every residue when `prune`. -/
def tchildren (d b k : ℕ) (top prune : Bool) (E : List ℕ) : List (List ℕ) :=
  cond prune ((children d b k top E).filter fun E' => !Nat.beq (reach d E' k) (full d))
    (children d b k top E)

/-- The supports grown from a list of roots, for `fuel` levels. -/
def tsupports (d b k : ℕ) (top prune : Bool) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, L => L
  | fuel + 1, L => L ++ tsupports d b k top prune fuel (L.flatMap (tchildren d b k top prune))

end Erdos361.Certificates.LowBandsDense.Kernel
