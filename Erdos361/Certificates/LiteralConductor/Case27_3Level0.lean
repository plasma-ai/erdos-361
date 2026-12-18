module

public import Erdos361.Certificates.LiteralConductor.Checker

/-! # Literal conductor certificates at order 27, target 3, level 0

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 1 admissible supports of size 0. -/
def supportsCase27_3Level0 : List (List ℕ) := [
  [],
]

/-- The 1 orbit certificates at this level. -/
def certsCase27_3Level0 : List Cert := [
  ⟨[], 1, [
    ⟨.site, [0], 1⟩,
  ], [1]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase27_3Level0 : (certsCase27_3Level0).all (certOK 27 3) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase27_3Level0 : levelOK 27 3 supportsCase27_3Level0 certsCase27_3Level0 = true := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
