module

public import Erdos361.Certificates.A4WedgeTernary.Leaves

/-!
# Certificate 11.A on the wedge, the split tree

The paths of the 3 passing leaves form a split tree of the root box.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.A4WedgeTernary

/-- The leaves form a split tree of the root box, and each passes. -/
theorem tree_ok : TreeOK :=
  treeOK_of_leaves [⟨_, _, _, _, leaf00⟩, ⟨_, _, _, _, leaf01⟩, ⟨_, _, _, _, leaf02⟩]
    (by decide +kernel)

end Erdos361.Certificates.A4WedgeTernary
