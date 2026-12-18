module

public import Erdos361.Certificates.Cert11A.Ternary

/-!
# Certificate 11.A on the wedge

The donor type `(3, 1)` at `σ = 59/140` with target `1/10` on the wedge `7/60 ≤ a ≤ 23/196` uses
the ternary path `Cert11A.ternary`. At each node `Cert11A.descend` clips the box to the
`β`-range `a + 3 c₀ ≤ β ≤ (1 - 2a - 6c₀)/4`. The split tree has root `a ∈ [7/60, 23/196]`.
-/

@[expose] public section

namespace Erdos361.Certificates.A4WedgeTernary

open Wedge

/-- The root box: `a ∈ [7/60, 23/196]` with the `β`-range of `Cert11A.clip`. -/
def rootBox : Box := ⟨7 / 60, 23 / 196, (Cert11A.clip (7 / 60)).1, (Cert11A.clip (7 / 60)).2⟩

/-- The test of the leaf at the end of `path`: the certificate with the host walks, windows
and cuts passes on the leaf box. -/
def leafOK (path : List Dir) (hosts : List (List Cert11A.Item)) (windows : List (ℤ × ℤ))
    (cuts : List (List ℚ)) : Bool :=
  Cert11A.ternary.certOK ⟨Cert11A.descend rootBox path, hosts, windows, cuts⟩ (1 / 10)

/-- A leaf whose test passes. -/
def Passing (path : List Dir) : Prop := ∃ hosts windows cuts, leafOK path hosts windows cuts = true

/-- The paths of the leaves form a split tree of depth at most 24, and every leaf passes. -/
def TreeOK : Prop := ∃ ps : List (List Dir), complete 24 ps = true ∧ ∀ p ∈ ps, Passing p

/-- The tree passes if the paths of a list of passing leaves form a split tree. -/
theorem treeOK_of_leaves (ls : List {p // Passing p})
    (h : complete 24 (ls.map Subtype.val) = true) : TreeOK :=
  ⟨ls.map Subtype.val, h, by
    simp only [List.mem_map]
    rintro _ ⟨l, -, rfl⟩
    exact l.2⟩

end Erdos361.Certificates.A4WedgeTernary
