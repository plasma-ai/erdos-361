module

public import Erdos361.Certificates.LiteralConductor.Checker

/-! # Literal conductor certificates at order 18, target 6, level 0

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 1 admissible supports of size 0. -/
def supportsCase18_6Level0 : List (List ℕ) := [
  [],
]

/-- The 1 orbit certificates at this level. -/
def certsCase18_6Level0 : List Cert := [
  ⟨[], 1, [
    ⟨.site, [0], 1⟩,
  ], [1]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase18_6Level0 : (certsCase18_6Level0).all (certOK 18 6) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase18_6Level0 : levelOK 18 6 supportsCase18_6Level0 certsCase18_6Level0 = true := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
