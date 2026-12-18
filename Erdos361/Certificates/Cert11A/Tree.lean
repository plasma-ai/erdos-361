module

public import Erdos361.Certificates.Cert11A.Leaves

/-!
# Split tree of the ternary path at the join

The paths of the 15 passing leaves form a split tree of the root box.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Cert11A

/-- The leaves form a split tree of the root box, and each passes. -/
theorem tree_ok : TreeOK :=
  treeOK_of_leaves [⟨_, _, _, _, leaf00⟩, ⟨_, _, _, _, leaf01⟩, ⟨_, _, _, _, leaf02⟩,
    ⟨_, _, _, _, leaf03⟩, ⟨_, _, _, _, leaf04⟩, ⟨_, _, _, _, leaf05⟩, ⟨_, _, _, _, leaf06⟩,
    ⟨_, _, _, _, leaf07⟩, ⟨_, _, _, _, leaf08⟩, ⟨_, _, _, _, leaf09⟩, ⟨_, _, _, _, leaf10⟩,
    ⟨_, _, _, _, leaf11⟩, ⟨_, _, _, _, leaf12⟩, ⟨_, _, _, _, leaf13⟩, ⟨_, _, _, _, leaf14⟩]
    (by decide +kernel)

end Erdos361.Certificates.Cert11A
